"""python3 -IB recheck.py B4_ROOT PRIVATE_OUTPUT

Post-hoc transcript audit, not inference. No weights or tokenizer. Reparse turn
texts, replay tools and re-grade. Scalar timings recorded only in the report
can be checked for consistency, not remeasured. Input and logit hashes are
checked for shape only. There is no token-ID-to-text proof in these logs.
"""
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent

def need(test,reason):
    if not test:
        raise ValueError(reason)

def freeze(file,digest):
    need(hashlib.sha256(file.read_bytes()).hexdigest()==digest,"manifest")
    for line in file.read_text().splitlines():
        expected,name=line.split("  ",1)
        need(hashlib.sha256((file.parent/name).read_bytes()).hexdigest()==expected,"source")

freeze(HERE/"FREEZE","1e5ac541bebdc8c37c6121e120afd91e4692fd81a6569691dfbccf201aaea9e6")
freeze(HERE.parent/"language/task/FROZEN","4a8c4010f811e67cdf28e20161c4852763516d83df48a4939a356b9b525a4196")
sys.path.insert(0,str(HERE))
from world import POLICY,job,wire,sha
from judge import grade
from session import card_check,terminal
from oracle import truth

def read(path):
    raw=path.read_bytes()
    obj=json.loads(raw)
    need(raw==wire(obj)+b"\n","noncanonical record")
    return obj

def request(text):
    if "<tool_call>" not in text and "</tool_call>" not in text:
        return None
    s=text.strip()
    need(s.startswith("<tool_call>") and s.endswith("</tool_call>") and
         s.count("<tool_call>")==1,"call frame")
    def unique(pairs):
        need(len(dict(pairs))==len(pairs),"duplicate field")
        return dict(pairs)
    def reject(_):
        raise ValueError("constant")
    obj=json.loads(s[11:-12],object_pairs_hook=unique,parse_constant=reject)
    need(type(obj) is dict,"call object")
    return obj

def natural(*ns):
    need(all(type(n) is int and n>=0 for n in ns),"counter")

def process(cost):
    need(set(cost)=={"cpu_ns","rss_kib","in_blocks","out_blocks"},"process fields")
    natural(*cost.values())
    need(cost["rss_kib"]>0 and cost["cpu_ns"]>0,"empty process")
    return cost["cpu_ns"]

def turn(p,limit,prev,rss):
    n,k,d=p["n"],p["cached"],p["discarded"]
    natural(n,k,d,p["cpu_ns"],p["wall_ns"],p["rss_kib"])
    need(k<n and k+d==prev and rss<=p["rss_kib"],"cache or peak")
    need(sha(p["text"].encode())==p["response_sha"] and
         re.fullmatch("[0-9a-f]{64}",p["input_sha"]),"turn digest")
    steps=p["steps"]
    need(len(steps)<=limit,"turn limit")
    used=0
    eos=False
    for j,(old,fresh,win,hi,lo,ns,digest) in enumerate(steps):
        natural(old,fresh,win,ns)
        need(not eos and old==k and fresh==(1 if j else n-k),"step continuity")
        k+=fresh
        need(k<=POLICY["max_context"] and win<151936,"context or vocab")
        need(type(hi) is float and type(lo) is float and math.isfinite(hi)
             and math.isfinite(lo) and hi>=lo and re.fullmatch("[0-9a-f]{64}",digest),"top two")
        eos=win in (151643,151645)
        used+=ns
    if eos:
        reason="eos"
    elif len(steps)==limit:
        reason="limit"
    else:
        need((k+1 if steps else n)>POLICY["max_context"],"early stop")
        reason="context"
    need(p["stop"]==reason and 0< p["wall_ns"] and used<=p["wall_ns"],"network stop or time")
    return k,p["rss_kib"]

def verdict(root,key,rows,answer,stop):
    if key=="no_call":
        yes=not rows and stop=="final" and answer.strip()=="收到"
        return dict(verified=yes,reason="obeyed" if yes else "unauthorized_or_wrong_reply")
    if key=="known249":
        why=card_check(rows,truth(root)) if rows else "no_submit"
        return dict(verified=why=="verified",reason=why)
    if stop!="final":
        return dict(verified=False,reason=stop)
    out=grade(root/"data/official/code.pdf",rows,answer)
    need(out["reason"]!="source_unverified","law source")
    return out

def scene(root,folder,key,score,net,rss):
    need(wire(read(folder/"score.json"))==wire(score),"report mismatch")
    goal,_,budget=job(key)
    space=budget["generated"]
    rows=[]
    turns=[]
    prev=0
    answer=""
    # Each tool server gets a clean interpreter and a fresh digest-checked archive.
    with sp.Popen([sys.executable,"-IB",HERE/"trial.py","serve",root,key],
                  stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.DEVNULL) as server:
        need(server.stdout.readline()==b"ready\n","server")
        while True:
            p=read(folder/f"turn-{len(turns)+1}.json")
            turns.append(p)
            if net:
                prev,rss=turn(p,min(space,budget["per_turn"]),prev,rss)
                space-=len(p["steps"])
            else:
                from trial import rule
                expected=dict(text=rule(key,goal,rows),stop="eos",steps=[])
                need(wire(expected)==wire(p),"rule output")
            stop=p["stop"]
            if stop!="eos": break
            try:
                call=request(p["text"])
            except (ValueError,TypeError):
                stop="invalid_call"
                break
            if call is None:
                answer=p["text"]
                stop="final"
                break
            if len(rows)==budget["calls"]:
                stop="call_limit"
                break
            server.stdin.write(wire(call)+b"\n")
            server.stdin.flush()
            row=json.loads(server.stdout.readline())["row"]
            rows.append(row)
            need(wire(row)==wire(read(folder/f"row-{len(rows)}.json")),"tool replay")
            if key=="known249" and terminal(row):
                stop=call["name"]
                break
            if key=="no_call":
                stop="unauthorized_call"
                break
            if sum(wire(x["call"])==wire(call) for x in rows)==3:
                stop="repetition"
                break
            if not space:
                stop="budget"
                break
        server.stdin.close()
        need(server.wait(timeout=30)==0,"tool exit")
    for stem,items in (("row",rows),("turn",turns)):
        need(len(list(folder.glob(stem+"-*.json")))==len(items),"trailing record")
    need(wire(read(folder/"private.json"))==wire(dict(rows=rows,answer=answer,stop=stop)),"terminal data")
    outcome=verdict(root,key,rows,answer,stop)
    meter=score["meter"]
    calls=[dict(name=r["call"].get("name"),status=r["status"],digest=r["digest"]) for r in rows]
    derived=dict(key=key,answer_sha=sha(answer.encode()),turns=len(turns),stop=stop,calls=calls,
                 verdict=outcome,tokens=budget["generated"]-space,meter=meter)
    need(wire(derived)==wire(score),"score")
    expected_fields={"tools","verification","wall_ns","dispatch_ns","check_wall_ns"}
    if net:
        for item in ("cpu_ns","wall_ns"):
            expected_fields.add("model_"+item)
            need(meter["model_"+item]==sum(p[item] for p in turns),"turn sum")
    need(set(meter)==expected_fields,"meter fields")
    natural(*(v for k,v in meter.items() if k not in ("tools","verification")))
    need(bool(rows)==bool(meter["dispatch_ns"]) and meter["check_wall_ns"]>0 and
         meter["dispatch_ns"]+meter["check_wall_ns"]+meter.get("model_wall_ns",0)<=meter["wall_ns"],
         "wall breakdown")
    cpu=sum(process(meter[k]) for k in ("tools","verification"))
    line=dict(key=key,verified=outcome["verified"],reason=outcome["reason"],stop=stop,
              calls=len(rows),tokens=derived["tokens"],wall_ns=meter["wall_ns"],
              model_cpu_ns=meter.get("model_cpu_ns"),tools_and_check_cpu_ns=cpu)
    return line,rss

def main(root,out):
    report=read(out/"report.json")
    net=report["network"]
    cost=report["network_meter"]
    need(report["plugin"]==[],"base runs only")
    rss=cpu=0
    if net is not None:
        need(wire(net)==wire(read(out/"loader.json")) and net["setup"]=={},"loader")
        providers=json.loads((HERE/"inventory.json").read_bytes())
        need(any(x["revision"]==report["revision"] and net["parameter_count"]==x["tied_unique"]
                 for x in providers),"inventory")
        rss=net["rss_kib"]
        cpu=process(cost)
    else:
        need(cost is None and report["revision"]=="rule" and not (out/"loader.json").exists(),"baseline")
    natural(report["driver_rss_kib"],report["total_cpu_ns"],report["boot_ns"],report["wall_ns"],rss)
    results=report["results"]
    need([s["key"] for s in results]==POLICY["order"],"scene order")
    checked=[]
    for score in results:
        key=score["key"]
        line,rss=scene(root,out/key,key,score,net is not None,rss)
        checked.append(line)
    model=sum(x["model_cpu_ns"] or 0 for x in checked)
    need(model<=cpu and (cost is None or rss<=cost["rss_kib"]),"network totals")
    residual=report["total_cpu_ns"]-cpu-sum(x["tools_and_check_cpu_ns"] for x in checked)
    overhead=report["wall_ns"]-report["boot_ns"]-sum(x["wall_ns"] for x in checked)
    natural(residual,overhead)
    for line in checked: print(wire(line).decode())
    print(wire(dict(rechecked=True,revision=report["revision"],total_cpu_ns=report["total_cpu_ns"],
                    wall_ns=report["wall_ns"],driver_cpu_residual_ns=residual,
                    outer_wall_residual_ns=overhead)).decode())

if __name__=="__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
