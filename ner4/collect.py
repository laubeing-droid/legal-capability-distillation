"""Three resumable, hash-locked chunks. Teacher and generated queries only."""
from pathlib import Path
import numpy as np
from collections import Counter
import os,sys,time,resource,hashlib
from codec import Codec
from teacher import session,MODEL,SHA,load,save,sha,verify,run,require
from material import queries


def collect(root,out):
    verify(root)
    start=time.perf_counter()
    cpu=time.process_time()
    tok=Codec(root/'vocab.txt')
    s=session(root/MODEL,3)
    items=list(queries())
    out.mkdir(mode=0o700,exist_ok=True)
    for j in range(3):
        chunk=items[j*1024:j*1024+1024]
        rows=[tok.encode(x) for f,h,x in chunk]
        dst=out/(str(j)+'.npz')
        rec=out/(str(j)+'.json')
        query_sha=hashlib.sha256(b'\0'.join(x.encode() for f,h,x in chunk)).hexdigest()
        if rec.exists():
            m=load(rec)
            require(m['sha256']==sha(dst) and m['queries']==query_sha and m['teacher']==SHA,'resume')
            continue
        ids=[a for a,b in rows]
        order=sorted(range(len(rows)),key=lambda i:len(ids[i]))
        zs=[None]*len(rows)
        for k in range(0,len(rows),16):
            ix=order[k:k+16]
            for i,z in zip(ix,run(s,[ids[a] for a in ix]),strict=True):
                zs[i]=z
        with dst.open('xb') as f:
            np.savez(f,ids=np.concatenate(ids),sizes=list(map(len,ids)),scores=np.concatenate(zs),
                offsets=np.concatenate([b for a,b in rows]))
        stats={}
        for family in ('contract','judgment','letter'):
            cls=Counter(int(y) for i,z in enumerate(zs) if chunk[i][0]==family for y in z[1:-1].argmax(1))
            stats[family]=dict(O=cls[0],B=cls[1]+cls[3]+cls[5],I=cls[2]+cls[4]+cls[6])
        now=time.perf_counter()
        proc=time.process_time()
        m=dict(sha256=sha(dst),teacher=SHA,queries=query_sha,source=sha(Path(__file__).with_name('material.py')),
               tokens=sum(len(a)-2 for a in ids),bytes=dst.stat().st_size,rows=len(rows),hard=sum(x[1] for x in chunk),
               wall=now-start,cpu=proc-cpu,rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,counts=stats)
        save(rec,m)
        print(j,m['tokens'],m['wall'],m['sha256'],flush=True)
        start,cpu=now,proc


if __name__=='__main__':
    os.umask(0o077)
    collect(*map(Path,sys.argv[1:]))
