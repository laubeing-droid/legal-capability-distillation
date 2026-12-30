"""Frozen inference process. Only text and opaque IDs enter. No links to holdout labels."""
from pathlib import Path
import json,os,sys,time,subprocess,resource,hashlib
import numpy as np
from codec import Codec
from teacher import sha,require,load,save,verify,run,session,MODEL,SHA
from infer import check_student
HERE=Path(__file__).resolve().parent
OLD=HERE.parent/'ner/results'

LOCK={'dev':'29fdc82cb5ac42ff79ece45651b41e1377d6f672c80203a63c100420d2790dfe',
      'blind':'4074b553cb260c8ca82badc82ee9d915eed57d23bb604179c21d225f11067afb'}
ORDER=['rules','teacher','tune','rows','natural-12','free-8','lex-8','shuffled-8','long-8','wide-8']
BLIND=ORDER+['pilot-8']  # Prespecified sensitivity check, never eligible for selection.
R4=HERE/'results'


def read(p):
    return [json.loads(x) for x in p.read_text().splitlines()]


def asset(root,base,name):
    if name=='rules':
        return None,1
    if name=='teacher':
        verify(root)
        return root/MODEL,1.
    if name in ('tune','rows'):
        folder=base/'old'/name
        if not folder.exists():
            folder=base.parent/('exp-'+name)
        require(sha(folder/'manifest.json')==sha(OLD/name/'manifest.json'),'old model')
    else:
        folder=base/'models'/name
        paths=R4/'locks.json'
        if paths.exists() and name in load(paths):
            require(sha(folder/'manifest.json')==load(paths)[name],'student lock')
    return check_student(folder,root)


def send(proc,obj):
    proc.stdin.write(json.dumps(obj,separators=(',',':'),ensure_ascii=False,allow_nan=False)+'\n')
    proc.stdin.flush()


def call(proc,request,s,acc):
    send(proc,request)
    while True:
        line=proc.stdout.readline()
        require(line,'LCA stopped')
        v=json.loads(line)
        if 'batch' not in v:
            require(v['id']==request['id'],'order')
            return v
        ids=v['batch']
        t=time.perf_counter()
        zs=run(s,ids)
        ms=(time.perf_counter()-t)*1000
        acc.append((ids,zs,ms))
        send(proc,dict(zs=[a.tolist() for a in zs],ms=ms))


def scoretime(ms):
    return {k:float(np.percentile(ms,q)) for k,q in [('p50',50),('p95',95)]}


def predict(root,base,name,stage,dest,repeats=1,strict=False):
    path,tau=asset(root,base,name)
    plain=stage!='kilo'
    if plain:
        src=base/stage/'inputs.jsonl'
        require(sha(src)==LOCK[stage],'input digest')
        docs=read(src)
        digest=sha(src)
    else:
        # Throughput only. Construct disjoint 1k strings from synthetic queries. No case evidence.
        from material import queries
        text=''.join(t for _,_,t in queries(512))
        docs=[dict(id=i,text=text[1000*i:1000*(i+1)]) for i in range(16)]
        require(all(len(x['text'])==1000 for x in docs),'length')
        digest=hashlib.sha256(text[:16000].encode()).hexdigest()
    require(all(set(d)=={'id','text'} for d in docs),'unlabeled docs only')
    pin=sha(path) if path else None
    if stage in ('blind','kilo'):
        require(name in BLIND and (R4/'locks.json').exists(),'not frozen')
        if name not in ('teacher','rules','tune','rows'):
            require(name in load(R4/'locks.json'),'not registered')
    dest.mkdir(mode=0o700)
    tok=Codec(root/'vocab.txt')
    start=time.perf_counter()
    s=session(path) if path else None
    init_ms=(time.perf_counter()-start)*1000
    model=dict(teacher=name=='teacher',tau=tau,sha=pin) if s else None
    args=['node',str(HERE/'action.ts')]+(['--strict'] if strict else [])
    all_ms=[]
    native_ms=[]
    peak=0
    traces=[]
    direct=[]
    pipeline=[]
    with subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1) as proc:
        a=time.perf_counter()
        warm=dict(id='startup',text='双方对原始票据的真实性未提出异议。',model=model,entities=[])
        call(proc,warm,s,[])
        warm_ms=(time.perf_counter()-a)*1000
        for rep in range(repeats):
            for d in docs:
                batches=[]
                t=time.perf_counter()
                receipt=call(proc,dict(d,model=model,entities=[]),s,batches)
                elapsed=(time.perf_counter()-t)*1000
                all_ms.append(elapsed)
                peak=max(peak,receipt.pop('rss_kib'))
                native_ms.append(receipt.pop('ms'))
                if model:
                    require(batches and receipt['projected']['meta']['modelSha256']==pin,'native pass')
                if rep==0:
                    for ids,zs,ms in batches:
                        pipeline.extend(zs)
                    traces.append(receipt)
                else:
                    earlier=traces[len(all_ms)%len(docs)-1]
                    require((earlier['id'],earlier['masked'],earlier['actions'])==
                        (d['id'],receipt['masked'],receipt['actions']),'unstable rendering')
        if plain and s:
            # Separate single segment for model-only metrics. Excluded from host timings.
            for d,receipt in zip(docs,traces,strict=True):
                ids,_=tok.encode(d['text'])
                z=run(s,[ids])[0]
                direct.append(z)
                v=call(proc,dict(d,frame=dict(ids=ids,z=z.tolist(),tau=tau,teacher=name=='teacher')),s,[])
                receipt['direct']=v['projected']
                receipt['direct_masked']=v['masked']
        proc.stdin.close()
        require(proc.wait()==0,'host exit')
    with (dest/'trace.jsonl').open('x') as f:
        for r in traces:
            f.write(json.dumps(r,ensure_ascii=False,separators=(',',':'))+'\n')
    raw={}
    for k,seq in [('direct',direct),('pipeline',pipeline)]:
        if seq:
            raw[k]=np.concatenate(seq)
            raw[k+'_sizes']=np.array(list(map(len,seq)))
    np.savez(dest/'raw.npz',**raw)
    cost=dict(name=name,stage=stage,sha=pin,tau=tau,docs=len(docs),repeats=repeats,strict=strict,
              tokenized_passes=len(pipeline),direct_tokens=sum(len(x)-2 for x in direct),
              bytes=path.stat().st_size if path else 0,inputs=digest,load_ms=init_ms,warm_ms=warm_ms,
              wall_ms=scoretime(all_ms),action_ms=scoretime(native_ms),samples=all_ms,host_ms=native_ms,
              python_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,node_kib=peak,
              raw=sha(dest/'raw.npz'),trace=sha(dest/'trace.jsonl'))
    save(dest/'cost.json',cost)
    print(stage,name,cost['docs'],cost['wall_ms'],flush=True)


if __name__=='__main__':
    os.umask(0o077)
    root,base,name,stage,dest,n,mode=sys.argv[1:]
    predict(Path(root),Path(base),name,stage,Path(dest),int(n),mode=='strict')
