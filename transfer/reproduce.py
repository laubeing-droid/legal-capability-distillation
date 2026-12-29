"""Linux offline reproduction from the authorized pristine archive in a fresh private directory."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MANIFEST = '7b942f0f5e32b1790642d60b043f64663c526893ecb42832782f4d5f9dec368a'


def run(root,out):
    if out.is_relative_to(root) or out.is_relative_to(HERE.parent):
        raise ValueError('use a new private output path outside source and Git')
    if hashlib.sha256((root/'SHA256SUMS').read_bytes()).hexdigest()!=MANIFEST:
        raise ValueError('archive manifest mismatch')
    os.umask(0o077)
    out.mkdir(mode=0o700)
    os.environ.update(OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1')
    b4 = root/'B4'
    subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'],check=True,cwd=root)
    stats = {}

    def step(name,script,*args):
        cmd = [sys.executable,'-IB' if script=='project' else '-B',HERE/(script+'.py'),*args]
        t = time.monotonic()
        with (out/(name+'.log')).open('xb') as log:
            proc = subprocess.Popen(cmd,stdout=log,stderr=subprocess.STDOUT,cwd=out)
            _,status,u = os.wait4(proc.pid,0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        stats[name] = dict(wall_s=time.monotonic()-t,cpu_s=u.ru_utime+u.ru_stime,rss_kib=u.ru_maxrss)
        if proc.returncode!=0:
            raise RuntimeError('inspect private log for '+name)
        print(name,'OK',flush=True)

    step('logits','fit',b4,out/'logits')
    step('replay','replay',b4,out/'logits',out/'replay')
    step('act','actions','fit',b4,out/'act')
    step('action_replay','actions','execute',b4,out/'act',out/'action_replay')
    step('ops','operators',b4,out/'ops')
    step('prepare','blocked','prepare',b4,out/'anchors')
    step('project','project',out/'anchors',out/'model')
    step('held','blocked','evaluate',b4,out/'anchors',out/'model',out/'blocked.json')
    step('certify','certify',b4,out/'anchors',out/'model/landmarks.json',out/'certificates.json')
    step('b2','b2paths',root,out/'b2')
    step('b3','b3paths','--root',root/'B3','--out',out/'b3')
    step('independent','check',b4,out)
    subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'],check=True,cwd=root)
    summary = dict(archive_manifest=MANIFEST,verified_before_after=True,
                   stages=stats,independent=json.loads((out/'independent.log').read_bytes()))
    (out/'check.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary['independent'])


if __name__=='__main__':
    run(*(Path(p).resolve() for p in sys.argv[1:]))
