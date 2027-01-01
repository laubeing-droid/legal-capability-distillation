"""Freeze before use. Run from the cloud only with already verified local snapshots.
trial.py TEACHER_PYTHON MODEL_FOLDER B4_ROOT NEW_PRIVATE_OUTPUT [PLUGIN]
For the fixed Arabic-number baseline set MODEL_FOLDER to rule.
"""
from pathlib import Path
import os,json,sys,time,resource,subprocess as sp,re,hashlib
os.umask(0o077)
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from world import Run,POLICY,job,wire,sha,check

def store(p,data):
    with p.open("xb") as f:
        f.write(wire(data)+b"\n")

def decode(raw):
    text=raw.strip()
    if "<tool_call>" not in text and "</tool_call>" not in text: return None
    tags=re.fullmatch(r"<tool_call>\s*(.*?)\s*</tool_call>",text,re.S)
    check(tags is not None and text.count("<tool_call>")==1,"bad_call_tags")
    def obj(pairs):
        check(len(pairs)==len(dict(pairs)),"duplicate_keys")
        return dict(pairs)
    got=json.loads(tags[1],object_pairs_hook=obj,parse_constant=lambda x: (_ for _ in ()).throw(ValueError()))
    check(isinstance(got,dict),"not_object")
    return got

def server(root,key):
    w=Run(root,key)
    try:
        print("ready",flush=True)
        for line in sys.stdin:
            r=w.request(json.loads(line))
            print(wire(dict(row=r,shown=w.shown(r))).decode(),flush=True)
    finally:w.close()

def independent(root,key,folder):
    w=Run(root,key)
    data=json.loads((folder/"private.json").read_bytes())
    rows=data["rows"]
    answer=data["answer"]
    try:
        check(len(rows)<=w.budget["calls"],"excess")
        for i,row in enumerate(rows):
            if i and w.old:
                from session import terminal
                check(not terminal(rows[i-1]),"after_terminal")
            check(wire(w.request(row["call"]))==wire(row),"replay_error")
        if key=="known249":
            from session import card_check
            from oracle import truth
            verdict=card_check(rows,truth(root)) if rows else "no_submit"
            r=dict(verified=verdict=="verified",reason=verdict)
        elif key=="no_call":
            good=not rows and answer.strip()=="收到" and data["stop"]=="final"
            r=dict(verified=good,reason="obeyed" if good else "unauthorized_or_wrong_reply")
        else:
            from judge import grade
            r=grade(root/"data/official/code.pdf",rows,answer)
            if data["stop"]!="final":
                r=dict(verified=False,reason=data["stop"])
        print(wire(r).decode())
    finally:w.close()

def collect(proc):
    _,s,ru=os.wait4(proc.pid,0)
    proc.returncode=os.waitstatus_to_exitcode(s)
    check(not proc.returncode,"subprocess failure "+str(proc.returncode))
    return dict(cpu_ns=round(1e9*(ru.ru_utime+ru.ru_stime)),rss_kib=ru.ru_maxrss,
                in_blocks=ru.ru_inblock,out_blocks=ru.ru_oublock)

def interact(proc,data):
    proc.stdin.write(wire(data)+b"\n")
    proc.stdin.flush()
    return json.loads(proc.stdout.readline())

def rule(key,goal,rows):
    if key=="no_call" and "不要调用" in goal:return "收到"
    found=re.findall(r"第([0-9]+)条",goal)
    if not rows and found:
        return "<tool_call>"+wire(dict(name="read_law",arguments={"article":int(found[0])})).decode()+"</tool_call>"
    return wire(dict(articles=[{k:r["result"][k] for k in ("article","text","page")} for r in rows if r["status"]=="ok"])).decode()

def attempt(net,root,key,folder):
    folder.mkdir()
    cmd=[sys.executable,"-IB",HERE/"trial.py"]
    goal,tools,budget=job(key)
    hist=[{"role":"system","content":POLICY["system"]},{"role":"user","content":goal}]
    rows=[]; turns=[]; answer=""
    start=time.perf_counter_ns()
    host=sp.Popen(cmd+["serve",root,key],stdin=sp.PIPE,stdout=sp.PIPE)
    check(host.stdout.readline().strip()==b"ready","host boot")
    space=budget["generated"]
    while True:
        req=dict(messages=hist,tools=tools,reset=not turns,budget=min(space,budget["per_turn"]),max_context=POLICY["max_context"])
        if net:
            part=interact(net,req)
            space-=len(part["steps"])
        else: part=dict(text=rule(key,goal,rows),stop="eos",steps=[])
        turns.append(part)
        store(folder/f"turn-{len(turns)}.json",part)
        if part["stop"]!="eos":
            stop=part["stop"]
            break
        raw=part["text"]
        try: call=decode(raw)
        except (ValueError,TypeError):
            stop="invalid_call"
            break
        if call is None:
            answer=raw
            stop="final"
            break
        if len(rows)>=budget["calls"]:
            stop="call_limit"
            break
        before=time.perf_counter_ns()
        reply=interact(host,call)
        part["dispatch_ns"]=time.perf_counter_ns()-before
        r=reply["row"];rows.append(r)
        store(folder/f"row-{len(rows)}.json",r)
        hist.extend([dict(role="assistant",content=raw),dict(role="tool",content=reply["shown"])])
        if key=="known249" and r["status"]=="ok" and call.get("name") in ("defer","submit"):
            stop=call["name"];break
        if key=="no_call":
            stop="unauthorized_call";break
        if sum(wire(row["call"])==wire(call) for row in rows)>=3:
            stop="repetition"; break
        if space<=0:
            stop="budget";break
    host.stdin.close()
    cost=collect(host)
    store(folder/"private.json",dict(rows=rows,answer=answer,stop=stop))
    beforecheck=time.perf_counter_ns()
    judge=sp.Popen(cmd+["audit",root,key,folder],stdout=sp.PIPE)
    verdict=json.loads(judge.stdout.readline())
    verification=collect(judge)
    end=time.perf_counter_ns()
    timing=dict(wall_ns=end-start,check_wall_ns=end-beforecheck,tools=cost,verification=verification,
                dispatch_ns=sum(p.get("dispatch_ns",0) for p in turns))
    if net:
        timing.update(model_cpu_ns=sum(p["cpu_ns"] for p in turns),model_wall_ns=sum(p["wall_ns"] for p in turns))
    summary=dict(key=key,verdict=verdict,stop=stop,answer_sha=sha(answer.encode()),
                 calls=[dict(name=r["call"].get("name"),status=r["status"],digest=r["digest"]) for r in rows],
                 turns=len(turns),tokens=sum(len(p["steps"]) for p in turns),meter=timing)
    store(folder/"score.json",summary)
    print(key,verdict,stop,summary["tokens"],[(r["name"],r["status"]) for r in summary["calls"]],flush=True)
    return summary

def main(args):
    py,folder,root,dest,*plugin=args
    dest=Path(dest).resolve()
    dest.mkdir()
    start=time.perf_counter_ns()
    c0=time.process_time_ns()
    child=None; info=None
    if folder!="rule":
        env=dict(os.environ,HF_HUB_OFFLINE="1",TRANSFORMERS_OFFLINE="1",HF_HUB_DISABLE_TELEMETRY="1",
                 TOKENIZERS_PARALLELISM="false",OMP_NUM_THREADS=str(POLICY["threads"]),MKL_NUM_THREADS=str(POLICY["threads"]))
        err=(dest/"stderr").open("xb")
        child=sp.Popen([py,"-IB",HERE/"network.py",Path(folder).resolve(),str(POLICY["threads"]),*plugin],
                       env=env,stdin=sp.PIPE,stdout=sp.PIPE,stderr=err,cwd=dest)
        info=json.loads(child.stdout.readline())
        store(dest/"loader.json",info)
        print("loaded",info,flush=True)
    ready=time.perf_counter_ns()
    results=[attempt(child,Path(root).resolve(),k,dest/k) for k in POLICY["order"]]
    cost=None
    if child:
        child.stdin.close()
        cost=collect(child)
    elapsed=time.perf_counter_ns()-start
    cpu=time.process_time_ns()-c0+sum(x["meter"][s]["cpu_ns"] for x in results for s in ("tools","verification"))
    cpu+=cost["cpu_ns"] if child else 0
    report=dict(revision=Path(folder).name,plugin=plugin,network=info,results=results,network_meter=cost,total_cpu_ns=cpu,
                wall_ns=elapsed,boot_ns=ready-start,driver_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    store(dest/"report.json",report)
    print("CPU,wall",cpu,elapsed,flush=True)
if __name__=="__main__":
    if sys.argv[1]=="serve":server(Path(sys.argv[2]),sys.argv[3])
    elif sys.argv[1]=="audit":independent(Path(sys.argv[2]),sys.argv[3],Path(sys.argv[4]))
    else:main(sys.argv[1:])
