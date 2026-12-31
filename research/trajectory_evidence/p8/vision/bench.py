"""Usage: python3 -IB bench.py ORIGINAL.onnx SET_DIR NEW_OUTPUT_DIR"""
import time, os, sys, json, subprocess, hashlib, resource
from pathlib import Path
source,data,dest=[Path(x).resolve() for x in sys.argv[1:]]
home=Path(__file__).resolve().parent
for row in (home/"pages.sha256").read_text().splitlines():
    d,f=row.split()
    assert hashlib.sha256((data/f).read_bytes()).hexdigest()==d
assert len(set(hashlib.sha256(f.read_bytes()).digest() for f in (data/"inputs").glob("*.png")))==24
dest.mkdir()
env={**os.environ,"OPENBLAS_NUM_THREADS":"1","OMP_NUM_THREADS":"1","MKL_NUM_THREADS":"1"}
cpu=min(os.sched_getaffinity(0))
os.sched_setaffinity(0,{cpu})
def step(name,script,output,*args):
    with output.open("xb") as out, (dest/(name+".stderr")).open("xb") as err:
        start=time.perf_counter_ns()
        p=subprocess.Popen([sys.executable,"-IB",home/script,*args],stdout=out,stderr=err,env=env,cwd=dest)
        _,status,u=os.wait4(p.pid,0)
        duration=time.perf_counter_ns()-start
        p.returncode=os.waitstatus_to_exitcode(status)
    with (dest/"cost.jsonl").open("a") as log:
        print(json.dumps(dict(step=name,code=p.returncode,core=cpu,wall_ns=duration,cpu_s=u.ru_utime+u.ru_stime,
                  peak_kib=u.ru_maxrss,read_blocks=u.ru_inblock,write_blocks=u.ru_oublock)),file=log)
    if p.returncode:raise RuntimeError(name)
step("extract","extract.py",dest/"extract.json",source,dest/"params")
(dest/"extract.json").rename(dest/"params/build.json")
for i in range(3):
    for lane in (["circuit","original"] if i%2==0 else ["original","circuit"]):
        key=lane+str(i)
        file=dest/(key+".npy")
        step(key,"run.py",dest/(key+".json"),lane,dest/"params" if lane=="circuit" else source,data/"inputs",file)
    for lane in ["original","circuit"]:
        key=lane+str(i)
        step("score-"+key,"score.py",dest/(key+"-judge.json"),dest/(key+".npy"),data/"truth")
