# Launch exactly once; exclusive output files. Stop at first executable failure.
import os,sys,time,subprocess,json,resource,hashlib
from pathlib import Path
os.umask(0o077)
os.sched_setaffinity(0,{1})
assert os.sched_getaffinity(0)=={1}
for name in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS']:os.environ[name]='1'
os.environ.update(PYTHONDONTWRITEBYTECODE='1',HF_HUB_OFFLINE='1',TRANSFORMERS_OFFLINE='1')
for manifest in ['INPUTS','FROZEN']:
 for entry in Path(manifest).read_text().splitlines():
  h,n=entry.split('  ',1)
  assert hashlib.sha256(Path(n).read_bytes()).hexdigest()==h
timefile=Path('execution.jsonl').open('x')
def launch(folder,out,cmd):
 with open(folder+'/'+out,'xb') as stream,open(folder+'/'+out+'.stderr','xb') as err:
  start=time.perf_counter_ns()
  pid=os.fork()
  if pid==0:
   os.dup2(stream.fileno(),1);os.dup2(err.fileno(),2)
   if folder!='check':os.chdir(folder)
   os.execvp(cmd[0],cmd)
  _,status,u=os.wait4(pid,0)
  rec=dict(folder=folder,receipt=out,status=status,wall_ns=time.perf_counter_ns()-start,cpu_s=u.ru_utime+u.ru_stime,rss_KiB=u.ru_maxrss,read_blocks=u.ru_inblock,write_blocks=u.ru_oublock)
  print(json.dumps(rec),file=timefile,flush=True);print(rec,flush=True)
  if status:sys.exit(1)
py=[sys.executable,'-B']
launch('compiler','build.log',['/usr/bin/gcc','-std=c11','-Werror','-Wall','-O3','-shared','-fPIC','../source/kernel.c','-o','kernel.so'])
launch('compiler','extract.json',py+['../source/extract.py'])
for k in ['candidate','reference']:
 launch(k,'time.json',py+['../source/run.py',k])
launch('check','result.json',py+['referee/judge.py'])
