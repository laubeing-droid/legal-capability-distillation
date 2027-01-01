"""Post-failure, conditional parameter test. Offline only.
pairs.py B4_ROOT PRIVATE_GROUP EXTRACT_Q EXTRACT_L NEW_PRIVATE_OUTPUT
"""
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from world import host,Run,check,sha,wire
from trial import collect,interact,store
from symbols import GLYPHS
from slot import PAT


def read(f):
    return json.loads(f.read_bytes())


def vocabulary(code):
    # Evaluation side only. This correspondence is never an extraction input.
    return sum(host.numeral(c)==d for c,d in zip(GLYPHS,code,strict=True))


def methods(files):
    yield "hand",None
    yield "no_scores",bytes(range(10))  # lexicographic tie under zero score
    for tag,f,i in zip(("q","l"),files,read(HERE/"inventory.json"),strict=True):
        x=read(f)
        check(x["revision"]==i["revision"] and sorted(x["selected"])==list(range(10)),"wrong snapshot")
        yield tag+"_independent",bytes(x["greedy"])
        yield tag+"_assignment",bytes(x["selected"])
        yield tag+"_rotated",bytes((d+1)%10 for d in x["selected"])


def world(root,label,binding,ids):
    w=Run(root,"formal")
    w.goal="依次读取给定条号及其唯一的本法明引，核验原文和页码"
    w.scope=sha(wire([w.scope,w.goal,ids,label,binding,sha((HERE/"SLOT").read_bytes())]))
    return w


def close(w):
    # Each read-only host has a separate temporary copy of the pinned modules.
    folder=str(w.host.folder/"data")
    w.close()
    sys.path.remove(folder)
    for name in list(sys.modules):
        if name=="compiler_core" or name.startswith("compiler_core."):
            del sys.modules[name]


def act(w,name,i):
    return w.request(dict(name=name,arguments=dict(article=i)))


def run(root,label,code,ids,folder):
    start=time.perf_counter_ns()
    cpu=time.process_time_ns()
    bind=sha(code) if code is not None else sha(b"host.numeral")
    w=world(root,label,bind,ids)
    if code is not None:
        worker=subprocess.Popen([sys.executable,"-IB",HERE/"slot.py"],cwd=folder,
                                 stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        worker.stdin.write(code.hex().encode()+b"\n")
    paths=[]
    for i in ids:
        a=act(w,"read_law",i)
        n=None
        if a["status"]=="ok":
            text=a["result"]["text"]
            if code is None:
                z=set(PAT.findall(text))
                if len(z)==1: n=host.numeral(z.pop())
            else:
                n=interact(worker,text)
        check(n is None or type(n) is int,"not an integer")
        b=act(w,"verify_law",n) if n is not None else None
        paths.append(dict(a=a,n=n,b=b))
    if code is not None:
        worker.stdin.close()
        collect(worker)
    close(w)
    store(folder/(label+".json"),paths)
    return dict(wall_ns=time.perf_counter_ns()-start,driver_cpu_ns=time.process_time_ns()-cpu,
                code_sha=bind,record_sha=sha((folder/(label+".json")).read_bytes()))


def check_paths(root,label,runinfo,cases,folder):
    # Audit only after closing the selector. Do not allow two matching wrong tools to pass.
    from judge import SOURCE
    file=folder/(label+".json")
    check(sha(file.read_bytes())==runinfo["record_sha"],"record")
    ids=[a["article"] for a,_ in cases]
    w=world(root,label,runinfo["code_sha"],ids)
    rows=[]
    for event,(source,target) in zip(read(file),cases,strict=True):
        i,j=source["article"],target["article"]
        n=event["n"]
        a=act(w,"read_law",i)
        b=act(w,"verify_law",n) if n is not None else None
        check(wire([a,b])==wire([event["a"],event["b"]]),"replay")
        def ok(x,truth):
            return x is not None and x["status"]=="ok" and x["result"]==dict(truth,sha256=SOURCE)
        rows.append(dict(source=i,target=j,predicted=n,source_exact=ok(a,source),target_exact=ok(b,target),
                         second_status=b["status"] if b else "none",
                         verified=ok(a,source) and n==j and ok(b,target),
                         last_receipt=(b or a)["digest"]))
    close(w)
    return dict(parameter_hits=sum(x["predicted"]==x["target"] for x in rows),
                exact_pairs=sum(x["verified"] for x in rows),paths=rows)


def total_cpu():
    return sum(r.ru_utime+r.ru_stime for r in (resource.getrusage(resource.RUSAGE_SELF),resource.getrusage(resource.RUSAGE_CHILDREN)))


def main(root,group,q,l,folder):
    os.umask(0o077)
    folder.mkdir()
    for line in (HERE/"SLOT").read_text().splitlines():
        h,name=line.split("  ")
        check(sha((HERE/name).read_bytes())==h,"changed protocol")
    truth=read(group)
    ids=[a["article"] for a,_ in truth["cases"]]
    check(ids==sorted(set(ids)) and len(ids)==truth["counts"]["pairs"]>0,"group")
    out={}
    for label,code in methods((q,l)):
        t=time.perf_counter_ns()
        c=total_cpu()
        info=run(root,label,code,ids,folder)
        mid=total_cpu()
        score=check_paths(root,label,info,truth["cases"],folder)
        out[label]=dict(**info,**score,symbol_hits=vocabulary(code) if code is not None else None,
                    execution_cpu_ns=round(1e9*(mid-c)),audit_cpu_ns=round(1e9*(total_cpu()-mid)),
                    incl_audit_ns=time.perf_counter_ns()-t)
    projection=[]
    for f in (q,l):
        x=read(f)
        projection.append({k:x[k] for k in ("revision","tensor_bytes","objective","second","cpu_ns","wall_ns","rss_kib")})
    print(json.dumps(dict(group_sha=sha(group.read_bytes()),counts=truth["counts"],build=projection,results=out),
                     ensure_ascii=True,sort_keys=True,indent=2))


if __name__=="__main__":
    main(*(Path(x).resolve() for x in sys.argv[1:]))
