"""Compare reached conditioned decisions only. Never compare different prompts as equal states."""
from pathlib import Path
import json,sys,hashlib
def load(p):
    return json.loads(p.read_bytes())
def check(test):
    if not test: raise ValueError("mismatched run")
def compare(a,b):
    left=load(a/"report.json")
    right=load(b/"report.json")
    check(left["mode"]=="dense" and right["mode"] in ("slice","thin"))
    out=[]
    for x,y in zip(left["results"],right["results"],strict=True):
        key=x["key"]
        check(key==y["key"])
        def events(r,item):
            file=r/(key+".json")
            check(hashlib.sha256(file.read_bytes()).hexdigest()==item["record_sha"])
            return [ev for s in load(file)["steps"] for ev in s["trace"]]
        u=events(a,x);v=events(b,y)
        gaps=[];p=0;exact=0;strict=0;agreement=0;hidden=0
        for e,f in zip(u,v):
            if e["prompt_sha"]!=f["prompt_sha"] or e["ids"]!=f["ids"]: break
            p+=1
            err=max(abs(s-t) for s,t in zip(e["scores"],f["scores"],strict=True))
            if f["margin"]>2*err:
                strict+=1
                check(e["winner"]==f["winner"])
            exact+=int(err==0)
            hidden+=int(e["hidden_sha"]==f["hidden_sha"])
            agreement+=int(e["winner"]==f["winner"])
            gaps.append(err)
            if e["winner"]!=f["winner"]:break
        out.append(dict(key=key,left_steps=len(u),right_steps=len(v),comparable=p,
            same_hidden=hidden,identical_scores=exact,same_winner=agreement,
            max_abs_observed=max(gaps) if gaps else None,strict_observed=strict,
            equal_trajectory=agreement==p==len(u)==len(v) and x["result_sha"]==y["result_sha"],
            both_verified=x["verdict"]["verified"] and y["verdict"]["verified"]))
    return dict(left=left["mode"],right=right["mode"],traces=out,
        cpu_ns_difference=left["total_cpu_ns"]-right["total_cpu_ns"],
        wall_ns_difference=left["wall_ns"]-right["wall_ns"],
        qualified_for_limited_comparison=all(t["both_verified"] and t["equal_trajectory"] for t in out),
        empirical_bounds_only=True,total_reduction_established=False)

if __name__=="__main__":
    print(json.dumps(compare(Path(sys.argv[1]),Path(sys.argv[2])),indent=2,sort_keys=True))
