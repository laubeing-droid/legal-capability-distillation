"""Run two human-coded controls on one public matter and one permission counterexample.
python3 -IB bench.py B4_ROOT NEW_PRIVATE_DIRECTORY
"""
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess as sp
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
PY=[sys.executable,"-IB"]
os.umask(0o077)
def cpu(r):
    return round((r.ru_utime+r.ru_stime)*10**9)

def watch(p):
    _,s,r=os.wait4(p.pid,0)
    p.returncode=os.waitstatus_to_exitcode(s)
    if p.returncode:
        raise RuntimeError("child failed: "+str(p.returncode))
    return dict(cpu_ns=cpu(r),max_rss_kib=r.ru_maxrss,read_blocks=r.ru_inblock,write_blocks=r.ru_oublock)

def once(root,out,kind):
    out.mkdir()
    cmd=PY+[HERE/"session.py"]
    right="no-verify" if kind=="denied" else "read"
    args=[root,right,out]
    start=time.perf_counter_ns()
    with tempfile.TemporaryDirectory() as run:
        # Two processes. Only the host receives the source and record directories.
        driver=sp.Popen(PY+["-c",(HERE/"reader.py").read_text(),kind],
                        cwd=run,stdin=sp.PIPE,stdout=sp.PIPE)
        srv=sp.Popen(cmd+["serve",*args],stdin=driver.stdout,stdout=driver.stdin,cwd=run)
        driver.stdin.close()
        control=watch(driver)
        tools=watch(srv)
        driver.stdout.close()
        first=time.perf_counter_ns()
        judge=sp.Popen(cmd+["audit",*args],stdout=sp.PIPE,cwd=run)
        review=watch(judge)
        result=json.loads(judge.stdout.read())
        judge.stdout.close()
    end=time.perf_counter_ns()
    rows=[json.loads(s) for s in (out/"private.jsonl").read_bytes().splitlines()]
    if len(rows)!=result["count"] or rows[-1]["digest"]!=result["last"]:
        raise ValueError("not the independently replayed sequence")
    # Export only measurements and IDs from our fixed controls. Never export a
    # free-text argument, source document, prompt, raw response or client log.
    selected=[]
    for r in rows:
        req=r["call"]
        p=req["arguments"]
        refs={k:v for k,v in p.items() if k in ("source","index","start","end","law","spelling","section")}
        if req["name"]=="submit":
            refs=p["evidence"]
        selected.append(dict(id=r["id"],op=req["name"],inputs=refs,status=r["status"],
                             sha256=r["digest"],result_bytes=len(json.dumps(
                               r["result"],ensure_ascii=False,separators=(",",":"),sort_keys=True).encode())))
    record=dict(route=kind,authority=right,scope=rows[0]["scope"],audit=result,receipts=selected)
    if result["verdict"]=="verified":
        record["facts"]=rows[-1]["call"]["arguments"]["card"]
    meter=dict(route=kind,control=control,tools=tools,verification=review,wall_execution_ns=first-start,
               wall_review_ns=end-first,cpu_ns=sum(x["cpu_ns"] for x in [control,tools,review]),
               wall_ns=end-start,largest_process_kib=max(x["max_rss_kib"] for x in [control,tools,review]),
               process_tree_peak=None,model_tokens=None,model_cost=None,human_time=None,
               calls=[json.loads(x) for x in (out/"calls.jsonl").read_bytes().splitlines()])
    return record,meter

def run(root,out):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    out.mkdir()
    with (out/"receipts.jsonl").open("x") as receipts,(out/"meter.jsonl").open("x") as meter:
        for mode in ("reason","cite","denied"):
            record,times=once(root,out/mode,mode)
            print(json.dumps(record,ensure_ascii=False,sort_keys=True),file=receipts,flush=True)
            print(json.dumps(times,sort_keys=True),file=meter,flush=True)
            print(mode,record["audit"],times["cpu_ns"],times["wall_ns"],flush=True)

if __name__=="__main__":
    run(*(Path(x).resolve() for x in sys.argv[1:]))
