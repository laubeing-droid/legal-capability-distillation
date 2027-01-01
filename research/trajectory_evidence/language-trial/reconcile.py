"""Keep literal, pre-existing width-normalized and post-hoc TOC checks separate.
reconcile.py B4_ROOT KEY COEF_Q COEF_L DUAL PRIVATE_RUN PROJECTION
"""
from pathlib import Path
from collections import Counter
import json
import sys
import time
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from group import build,collect
from pairs import read,methods,vocabulary
from world import wire,check,sha
from judge import norm,SOURCE
from slot import parameter
from toc import Contents


def reconcile(root,key,q,l,dual,folder,summary):
    pdf=root/"data/official/code.pdf"
    ref=build(pdf)
    proj=read(summary)
    check(ref==read(key) and proj["group_sha"]==sha(key.read_bytes()) and ref["counts"]==proj["counts"],"group")
    for f,z,item in zip((q,l),read(dual),proj["build"],strict=True):
        b=read(f)
        check(sha(f.read_bytes())==z["file_sha"] and z["code_sha"]==sha(bytes(b["selected"])) and
              z["gap"]==b["objective"]-b["second"] and z["revision"]==b["revision"] and
              all(b.get(k)==v for k,v in item.items()),"coefficient")
    before=time.perf_counter_ns()
    cpu=time.process_time_ns()
    index=Contents(pdf,SOURCE)
    timing=dict(index_cpu_ns=time.process_time_ns()-cpu,index_wall_ns=time.perf_counter_ns()-before)
    source,_,_,_=collect(pdf)
    outputs=Counter()
    for i,(p,raw,text) in index.pages.items():
        e=source[i]
        outputs["all"]+=1
        outputs["same_page"]+=int(p==e["page"])
        outputs["norm_match"]+=int(p==e["page"] and norm(raw)==e["text"])
        outputs["toc_match"]+=int(p==e["page"] and norm(text)==e["text"])
        outputs["worse"]+=int(p==e["page"] and norm(raw)==e["text"] and norm(text)!=e["text"])
    report={}
    diagnostics={}
    for tag,code in methods((q,l)):
        file=folder/(tag+".json")
        previous=proj["results"][tag]
        check(previous["record_sha"]==sha(file.read_bytes()) and
              previous["code_sha"]==sha(code if code is not None else b"host.numeral"),"raw or code")
        if code is not None:check(previous["symbol_hits"]==vocabulary(code),"symbol hits")
        totals=Counter(dict(ordinal=0,literal=0,normalized=0,after_toc=0,refused=0,incorrect_but_ok=0))
        targets=set()
        for event,pair,line in zip(read(file),ref["cases"],previous["paths"],strict=True):
            n=event["n"]
            i,j=[a["article"] for a in pair]
            check([i,j,n]==[line["source"],line["target"],line["predicted"]],"pair")
            if code is not None and event["a"]["status"]=="ok":
                check(parameter(event["a"]["result"]["text"],code)==n,"selector")
            if n==j:
                totals["ordinal"]+=1
                targets.add(j)
            if event["b"] is not None:
                totals["refused"]+=int(event["b"]["status"]=="rejected")
                totals["incorrect_but_ok"]+=int(n!=j and event["b"]["status"]=="ok")
            tests=[]
            for r,w in zip([event["a"],event["b"]],pair):
                same=False
                if r and r["status"]=="ok":
                    v=r["result"]
                    same=(v["article"],v["page"],v["sha256"])==(w["article"],w["page"],SOURCE)
                if not same:
                    tests.append((False,False,False))
                    continue
                t=v["text"]
                c=index.clean(v)
                tests.append((t==w["text"],norm(t)==w["text"],norm(c)==w["text"]))
                if norm(t)!=w["text"] and norm(c)==w["text"]:
                    diagnostics[str(w["article"])]=dict(page=w["page"],trailing_characters=len(t)-len(c))
            check([x[0] for x in tests]==[line["source_exact"],line["target_exact"]],"literal check")
            for k,field in enumerate(["literal","normalized","after_toc"]):
                totals[field]+=int(n==j and all(x[k] for x in tests))
        check(totals["literal"]==previous["exact_pairs"] and totals["ordinal"]==previous["parameter_hits"],"totals")
        report[tag]=dict(totals,distinct_hit_targets=len(targets))
    return dict(projection_sha=sha(summary.read_bytes()),group_sha=proj["group_sha"],
                cross_extractor=outputs,heading_adjustments=diagnostics,checks=report,**timing)


if __name__=="__main__":
    print(json.dumps(reconcile(*(Path(p) for p in sys.argv[1:])),sort_keys=True,indent=2))
