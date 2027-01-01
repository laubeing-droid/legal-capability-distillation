"""Public projection of a completed controlled run. Recheck each local tool outcome.
python3 -IB comparison.py B4_ROOT PRIVATE_RUN_FOLDER
"""
from pathlib import Path
import sys,hashlib,subprocess,json,math
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from assist import CONF,wire,sha,check
def read(f):return json.loads(f.read_bytes())

def check_files():
    for name in ["FREEZE","CONDITIONAL"]:
        for line in (HERE/name).read_text().splitlines():
            h,f=line.split("  ")
            check(sha((HERE/f).read_bytes())==h,"config or source changed")

def project(root,folder):
    check_files()
    report=read(folder/"report.json")
    kind=report["mode"]
    check(kind in CONF["modes"],"mode")
    measured=kind not in ["literal","reference"]
    setup=read(folder/"network.json") if measured else None
    binding=sha(wire([kind,setup,sha((HERE/"inventory.json").read_bytes())]))
    check(report["binding"]==binding,"binding")
    h=0
    cut=0
    info=None
    if measured:
        cut=768 if kind=="thin" else 0
        check(setup["base_params"]==596049920-28*3072*cut,"weight size")
        h=setup["head_rows"]
        check(h==(151936 if kind=="dense" else len(setup["readout_ids"])),"head")
        check(setup["extra_head"]==(0 if kind=="dense" else h*1024),"head allocation")
        if cut:
            check(len(setup["filter"])==28,"layers")
            for i,row in enumerate(setup["filter"]):
                ids=read(folder/("keep%02d.json"%i))
                check(len(ids)==3072-cut and ids==sorted(set(ids)) and ids[0]>=0 and ids[-1]<3072,"index")
                check(sha(b"".join(j.to_bytes(8,"little") for j in ids))==row["kept_sha"],"channel identity")
        info={k:setup[k] for k in ["original_params","base_params","extra_head","head_rows","construction_ns","construction_cpu_ns"]}
    data=[]
    host_ns=check_ns=0
    largest=report["parent_rss_kib"]
    procs=report["network"]
    if measured:largest=max(largest,procs["rss_kib"])
    for item,key in zip(report["results"],CONF["order"],strict=True):
        path=folder/(key+".json")
        check(key==item["key"] and sha(path.read_bytes())==item["record_sha"],"record")
        rec=read(path)
        check(sha(rec["answer"].encode())==item["result_sha"],"terminal")
        grade=json.loads(subprocess.check_output([sys.executable,"-IB",HERE/"assist.py","audit",root,key,path,kind,binding]))
        check(grade==item["verdict"],"grade")
        check(grade["reason"] in ("verified","obeyed","unauthorized_call","missing_receipts","repetition",
                  "premature_reference","answer_article","answer_text","answer_page","answer_count"),"unknown grade")
        events=[];branches=[];m=0;lo=0;hi=0;forced=0;maxkv=0
        for step in rec["steps"]:
            cmd=step["call"]
            if cmd is None:events.append({"stop":True})
            else:
                name,num=cmd["name"],cmd["arguments"]["article"]
                check(name in ["read_law","verify_law"] and type(num) is int and 1<=num<=1260,"call")
                row=step["row"]
                events.append(dict(name=name,article=num,status=row["status"],digest=row["digest"],ns=step["dispatch_ns"]))
            if not measured:continue
            forced+=step["forced"]
            for a in step["trace"]:
                n,p=a["new"],a["prefix"]
                check(n>0 and p>=0 and n+p<=8192,"row span")
                check(set(a["ids"])<=set(setup["readout_ids"]),"row selection")
                check(all(math.isfinite(s) for s in a["scores"]),"finite logits")
                scores=sorted(a["scores"],reverse=True)
                check(a["margin"]==scores[0]-scores[1],"margin")
                m+=n
                lo+=n*p+n*(n+1)//2
                hi+=n*(n+p)
                maxkv=max(maxkv,(n+p)*114688)
                branches.append(dict(n=n,p=p,input_sha=a["prompt_sha"],hidden_sha=a["hidden_sha"],
                       support=len(scores),choice_id=a["winner"],margin=a["margin"],logits_sha=sha(wire(a["scores"]))))
        base=28*1024*m*(2*2048+2*1024+3*(3072-cut))
        top=1024*h*len(branches)
        calc=None if not measured else dict(rows=m,branches=len(branches),fixed=forced,ffn_reduction_mac=28*1024*m*3*cut,
              head_mac=top,core_mac=base,causal_shape_mac=base+top+lo*114688,
              rectangular_shape_mac=base+top+hi*114688,largest_step_kv_payload_bytes=maxkv,
              forward_phase_cpu_ns=sum(t["cpu_ns"] for t in rec["steps"]))
        host_ns+=item["tools"]["cpu_ns"]
        check_ns+=item["verification"]["cpu_ns"]
        largest=max(largest,item["tools"]["rss_kib"],item["verification"]["rss_kib"])
        data.append(dict(key=key,grade=grade,events=events,branches=branches,compute=calc,
                   answer_sha=item["result_sha"],record_sha=item["record_sha"],wall_ns=item["wall_ns"],
                   tool_cpu_ns=item["tools"]["cpu_ns"],judge_cpu_ns=item["verification"]["cpu_ns"]))
    driver=report["total_cpu_ns"]-host_ns-check_ns-(procs["cpu_ns"] if measured else 0)
    check(driver>=0 and sum(r["wall_ns"] for r in data)+report["boot_ns"]<=report["wall_ns"],"cost")
    return dict(mode=kind,network=info,report_sha=sha((folder/"report.json").read_bytes()),binding=binding,
                total_cpu_ns=report["total_cpu_ns"],wall_ns=report["wall_ns"],boot_ns=report["boot_ns"],
                driver_cpu_ns=driver,network_cpu_ns=procs["cpu_ns"] if measured else None,
                single_process_rss_kib=largest,tree_peak_bytes=None,hardware_ops=None,
                tasks=data,all_verified=all(r["grade"]["verified"] for r in data),total_reduction_established=False)

if __name__=="__main__":
    print(json.dumps(project(Path(sys.argv[1]),Path(sys.argv[2])),sort_keys=True,indent=2))
