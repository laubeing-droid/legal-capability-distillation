"""Post-failure branch intervention. Never mutate or rescore the original outcome.
Run only on the independently joined Qwen slice trace. No model is called here.
intervention.py B4_ROOT PRIVATE_SLICE COEF_Q NEW_PRIVATE_DIRECTORY
"""
from pathlib import Path
import json,os,sys,time,resource
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from assist import protocol,compile_card
from pairs import close,read
from world import sha,wire,check,host
from trial import store
from slot import PAT,parameter
from judge import grade


def mode_code(tag,chosen):
    if tag=="weight":return chosen
    if tag=="neutral":return list(range(10))
    if tag=="shifted":return [(v+1)%10 for v in chosen]
    if tag=="manual":return None
    raise ValueError("unknown control")


def revise(code,first,attempt):
    # Inputs end BEFORE the second dispatch. No use of its real response or the answer key.
    if first["status"]!="ok" or first["result"]["article"]!=attempt["arguments"]["article"]:
        return attempt
    text=first["result"]["text"]
    if code is None:
        fields=set(PAT.findall(text))
        n=host.numeral(fields.pop()) if len(fields)==1 else None
    else:
        n=parameter(text,code)
    if n is None:return attempt
    return dict(name=attempt["name"],arguments={"article":n})


def run(root,key,binding,original,tag,chosen):
    c=mode_code(tag,chosen)
    w=protocol(root,key,"slice",binding)
    w.scope=sha(wire([w.scope,tag,c,sha(Path(__file__).read_bytes()),sha((HERE/"SLOT").read_bytes())]))
    try:
        first=w.request(original[0]["call"])
        # A changed evidence parent invalidates the old model choice. Same call,
        # status, source hash and full body are necessary; issue new receipt IDs.
        prior=original[0]["row"]
        for k in ("call","status","id","result"):
            check(wire(first[k])==wire(prior[k]),"new evidence")
        cmd=revise(c,first,original[1]["call"])
        if cmd==original[1]["call"]:return None
        second=w.request(cmd)
        card=compile_card(w.rows)
        return dict(receipts=w.rows,card=card)
    finally:close(w)


def cpu():
    return sum(t.ru_utime+t.ru_stime for t in (
        resource.getrusage(resource.RUSAGE_SELF),resource.getrusage(resource.RUSAGE_CHILDREN)))


def main(root,folder,coef,dest):
    dest.mkdir()
    original=read(folder/"report.json")
    view=read(HERE/"slice1-checked.json")
    seal=next(x for x in (json.loads(line) for line in (HERE/"joined.jsonl").read_text().splitlines())
              if x["run"]=="slice1")
    check(original["mode"]=="slice" and
          sha((folder/"report.json").read_bytes())==view["report_sha"]==seal["report"],"source")
    for name in ("slice1-checked.json","slice1-token.json"):
        check(sha((HERE/name).read_bytes())==seal["projections"][name],"trace")
    checked=read(HERE/"dual.json")[0]
    check(sha(coef.read_bytes())==checked["file_sha"],"extract")
    chosen=read(coef)["selected"]
    check(sha(bytes(chosen))==checked["code_sha"],"coefficients")
    results=[]
    for item,summary in zip(original["results"],view["tasks"],strict=True):
        key=item["key"]
        file=folder/(key+".json")
        check(key==summary["key"] and item["record_sha"]==summary["record_sha"]==sha(file.read_bytes()),"trace")
        steps=read(file)["steps"]
        cases={}
        # Applicability uses only policy state before the next dispatch, not its verdict.
        if key!="no_call" and len(steps)>=2 and steps[0]["call"] and steps[1]["call"]:
            for tag in ("weight","neutral","shifted","manual"):
                start=time.perf_counter_ns()
                c0=cpu()
                branch=run(root,key,original["binding"],steps,tag,chosen)
                if not branch:continue
                path=dest/(key+"-"+tag+".json")
                store(path,branch)
                replay=run(root,key,original["binding"],steps,tag,chosen)
                check(wire(replay)==wire(read(path)),"replay")
                verdict=grade(root/"data/official/code.pdf",replay["receipts"],replay["card"])
                row=branch["receipts"][1]
                cases[tag]=dict(name=row["call"]["name"],article=row["call"]["arguments"]["article"],
                    status=row["status"],last_receipt=row["digest"],source_first=steps[0]["row"]["digest"],
                    outcome=verdict,answer_sha=sha(branch["card"].encode()),record_sha=sha(path.read_bytes()),
                    additional_cpu_ns=round(1e9*(cpu()-c0)),additional_wall_ns=time.perf_counter_ns()-start)
        results.append(dict(key=key,observed=summary["grade"],interventions=cases))
    print(json.dumps(dict(report=seal["report"],post_hoc=True,base_cpu_ns=view["total_cpu_ns"],
        base_wall_ns=view["wall_ns"],extract_cpu_ns=read(coef)["cpu_ns"],extract_wall_ns=read(coef)["wall_ns"],
        results=results,total_reduction_established=False),indent=2,sort_keys=True))


if __name__=="__main__":
    os.umask(0o077)
    main(*(Path(x).resolve() for x in sys.argv[1:]))
