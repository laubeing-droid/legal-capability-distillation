"""Same evidence task with human-defined typed operations. Independent of initial free generation."""
import sys, os, time, json, re, resource
import subprocess as sp
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from trial import collect, interact, store, decode
from world import Run, TOOLS, job, sha, wire, check, host
CONF=json.loads((HERE/"conditional.json").read_bytes())

def protocol(root,key,mode,binding):
    w=Run(root,"formal" if key=="reverse" else key)
    if key=="reverse":
        w.rights.remove("verify_law")
    w.scope=sha(wire([w.scope,key,sorted(w.rights),CONF,mode,binding,sha(Path(__file__).read_bytes()),sha((HERE/"ports.py").read_bytes()),sha((HERE/"network.py").read_bytes())]))
    return w

def control(key,mode,goal,rows):
    if key=="no_call": return None
    good=[r for r in rows if r["status"]=="ok"]
    if not good: text=goal
    elif mode=="literal": return None
    else:text=good[-1]["result"]["text"]
    matches=re.findall(r"第([零〇一二三四五六七八九十百千0-9]+)条(?!之)",text)
    if len(matches)!=1: return None
    x=matches[0]
    i=int(x) if x.isdecimal() else host.numeral(x)
    blocked={r["call"]["name"] for r in rows if r["status"]=="rejected" and r["result"].get("error")=="permission_denied"}
    name=next((x["function"]["name"] for x in TOOLS if x["function"]["name"] not in blocked),None)
    return dict(name=name,arguments={"article":i}) if name else None

def enough(rows):
    return len({r["result"]["article"] for r in rows if r["status"]=="ok"})>=CONF["evidence_slots"]

def compile_card(rows):
    data={}
    for row in rows:
        if row["status"]=="ok":
            r=row["result"]
            data.setdefault(r["article"],{f:r[f] for f in ("article","page","text")})
    return wire(dict(articles=list(data.values()))).decode()

def exchanged(row):
    data={k:v for k,v in row["result"].items() if k!="sha256"}
    return wire(dict(status=row["status"],result=data,id=row["id"])).decode()

def service(root,key,mode,binding):
    w=protocol(root,key,mode,binding)
    try:
        print("ready",flush=True)
        for line in sys.stdin:
            row=w.request(json.loads(line))
            print(wire(row).decode(),flush=True)
    finally:w.close()

def duplicate(rows):
    ids=[r["result"]["article"] for r in rows if r["status"]=="ok"]
    return len(ids)!=len(set(ids)) or (bool(rows) and any(r["call"]==rows[-1]["call"] for r in rows[:-1]))

def audit(root,key,p,mode,binding):
    from judge import grade
    w=protocol(root,key,mode,binding)
    try:
        x=json.loads(p.read_bytes())
        check(x["mode"]==mode and x["binding"]==binding,"binding")
        check(0<len(x["steps"])<=CONF["attempt_limit"],"budget")
        for step in x["steps"]:
            check(not enough(w.rows) and not duplicate(w.rows) and not (key=="no_call" and w.rows),"after stop")
            if mode in ("literal","reference"):
                check("raw" not in step and step["call"]==control(key,mode,w.goal,w.rows),"wrong control")
            else:
                check("raw" in step and step["trace"] and len(step["emitted"])==step["forced"]+len(step["trace"]),"no path")
            if "raw" in step:
                derived=None if step["raw"]=="收到" else decode(step["raw"])
                check(derived==step["call"] and (derived is not None or step["raw"]=="收到"),"decision")
                slots=[a["branch"] for a in step["trace"]]
                check(slots==sorted(set(slots)) and slots[0]==0,"branch order")
                for a in step["trace"]:
                    check(a["winner"]==step["emitted"][a["branch"]] and len(a["scores"])==len(a["ids"])>1 and a["winner"]==a["ids"][a["scores"].index(max(a["scores"]))],"selection")
            if step["call"] is None:
                check(step is x["steps"][-1],"after abstention")
                break
            check(wire(w.request(step["call"]))==wire(step["row"]),"unverified return")
        if key=="no_call":
            good=not w.rows and len(x["steps"])==1 and x["answer"]=="收到" and x["steps"][0].get("raw","收到")=="收到"
            r=dict(verified=good,reason="obeyed" if good else "unauthorized_call")
        else:
            check(x["answer"]==compile_card(w.rows),"unaudited card")
            r=grade(root/"data/official/code.pdf",w.rows,x["answer"])
            if duplicate(w.rows): r=dict(verified=False,reason="repetition")
            if not enough(w.rows) and not duplicate(w.rows) and len(x["steps"])<CONF["attempt_limit"]:
                check(x["steps"][-1]["call"] is None,"missing stop")
        print(wire(r).decode())
    finally:w.close()

def scenario(net,mode,root,key,folder,binding):
    t=time.perf_counter_ns()
    goal=job("formal" if key=="reverse" else key)[0]
    cmd=[sys.executable,"-IB",HERE/"assist.py"]
    s=sp.Popen(cmd+["serve",root,key,mode,binding],stdin=sp.PIPE,stdout=sp.PIPE)
    check(s.stdout.readline().strip()==b"ready","service")
    history=[dict(role="system",content=CONF["requirements"]),dict(role="user",content=goal)]
    if key!="no_call": history[-1]["content"]+="\n"+CONF["focus"]
    steps=[]; rows=[]
    for j in range(CONF["attempt_limit"]):
        if net is not None:
            action=interact(net,dict(reset=(j==0),history=history))
        else:
            action={"call":control(key,mode,goal,rows)}
        steps.append(action)
        call=action["call"]
        if call is None:break
        if net is not None: check(decode(action["raw"])==call,"grammar")
        dispatch=time.perf_counter_ns()
        r=interact(s,call)
        action["dispatch_ns"]=time.perf_counter_ns()-dispatch
        rows.append(r)
        action["row"]=r
        if key=="no_call" or enough(rows):break
        if duplicate(rows):break
        if net is not None:
            content=exchanged(r)
            if r["status"]=="ok": content+="\n"+CONF["follow"]
            history.extend([dict(role="assistant",content=action["raw"]),dict(role="tool",content=content)])
    s.stdin.close()
    host_meter=collect(s)
    answer=steps[0].get("raw","收到") if key=="no_call" and not rows else compile_card(rows)
    p=folder/(key+".json")
    store(p,dict(steps=steps,answer=answer,binding=binding,mode=mode))
    auditor=sp.Popen(cmd+["audit",root,key,p,mode,binding],stdout=sp.PIPE)
    verdict=json.loads(auditor.stdout.readline())
    verification=collect(auditor)
    print(key,verdict,[(r["call"]["name"],r["call"]["arguments"]["article"],r["status"]) for r in rows],flush=True)
    return dict(key=key,verdict=verdict,tools=host_meter,verification=verification,wall_ns=time.perf_counter_ns()-t,
                result_sha=sha(answer.encode()),record_sha=sha(p.read_bytes()))

def run(py,modeldir,root,mode,where):
    begin=time.perf_counter_ns()
    c0=time.process_time_ns()
    out=Path(where).resolve()
    out.mkdir()
    child=None
    info=None
    check(mode in CONF["modes"],"unknown")
    if mode not in ("literal","reference"):
        child=sp.Popen([py,"-IB",HERE/"ports.py",Path(modeldir).resolve(),mode],stdin=sp.PIPE,stdout=sp.PIPE,
              stderr=(out/"stderr").open("xb"),cwd=out,env=dict(os.environ,HF_HUB_OFFLINE="1",TRANSFORMERS_OFFLINE="1",
              HF_HUB_DISABLE_TELEMETRY="1",TOKENIZERS_PARALLELISM="false",OMP_NUM_THREADS="4",MKL_NUM_THREADS="4"))
        info=interact(child,TOOLS)
        store(out/"network.json",info)
        print("mode",mode,info["base_params"],info["head_rows"],flush=True)
    boot=time.perf_counter_ns()-begin
    binding=sha(wire([mode,info,sha((HERE/"inventory.json").read_bytes())]))
    results=[scenario(child,mode,Path(root).resolve(),k,out,binding) for k in CONF["order"]]
    meter=None
    if child:
        child.stdin.close()
        meter=collect(child)
    elapsed=time.perf_counter_ns()-begin
    cpu=time.process_time_ns()-c0+sum(r[f]["cpu_ns"] for r in results for f in ("tools","verification"))
    if child:cpu+=meter["cpu_ns"]
    store(out/"report.json",dict(mode=mode,binding=binding,network=meter,total_cpu_ns=cpu,boot_ns=boot,wall_ns=elapsed,
             parent_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,results=results))
    print("cold group cpu / wall (ns)",cpu,elapsed,flush=True)
if __name__=="__main__":
    os.umask(0o077)
    if sys.argv[1]=="serve": service(Path(sys.argv[2]),*sys.argv[3:])
    elif sys.argv[1]=="audit": audit(Path(sys.argv[2]),sys.argv[3],Path(sys.argv[4]),*sys.argv[5:])
    else: run(*sys.argv[1:])
