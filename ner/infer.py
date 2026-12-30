"""Isolated prediction. No annotation imports. Timings include CPU ONNX calls and array packing."""
import os
import json
from pathlib import Path
import sys
import resource
import time
import subprocess
import numpy as np
from codec import Codec,decode
from teacher import load,sha,require,run,session,verify,save,MODEL,LABELS,SHA

HERE=Path(__file__).resolve().parent
FROZEN='c0cf6e08ced7fb2e316257467720cf324e4b3569bea1379ecab636b2a7303f68'


def check_student(model,vocab):
    p=model/'manifest.json'
    m=load(p)
    require(m['labels']['id2label']=={str(i):s for i,s in enumerate(LABELS)} and
            m['bio_decode']=='viterbi' and m['teacher']==SHA and m['model']=='s1.onnx','contract')
    for name,v in m['files'].items():
        require(name in {'s1.onnx','vocab.txt','special_tokens_map.json','tokenizer_config.json'},'asset')
        f=(model if name=='s1.onnx' else vocab)/name
        require(f.stat().st_size==v['bytes'] and sha(f)==v['sha256'],'mismatched '+name)
    require(set(m['files'])=={'s1.onnx','vocab.txt','special_tokens_map.json','tokenizer_config.json'}
            and .2<=m['tau_cal']<=20.,'missing assets or invalid temperature')
    return model/m['model'],m['tau_cal']


def vit(rows):
    data=''.join(json.dumps(x,allow_nan=False,separators=(',',':'))+'\n' for x in rows)
    proc=subprocess.run(['node',str(HERE/'viterbi.ts')],text=True,input=data,capture_output=True,check=True)
    result=[json.loads(line) for line in proc.stdout.splitlines()]
    require([r['id'] for r in result]==[r['id'] for r in rows],'TS output order')
    return [r['labels'] for r in result]


def predictions(s,encoded,tau,teacher):
    tokenized=[v[0] for v in encoded]
    z=[]
    for i in range(0,len(encoded),16):
        z.extend(run(s,tokenized[i:i+16]))
    greedy=[row.argmax(-1).tolist() for row in z]
    t=time.perf_counter()
    labels=greedy if teacher else vit([dict(id=i,ids=ids,z=row.tolist(),tau=tau)
            for i,(row,ids) in enumerate(zip(z,tokenized,strict=True))])
    return z,greedy,labels,time.perf_counter()-t


def entities(encoded,path):
    ids,offsets=encoded
    return decode(path,offsets,with_review=True,token_ids=ids)


def infer_one(model,vocab,text):
    """Python-facing sidecar. Return candidates; caller must retain LCA review and authority gates."""
    require(isinstance(text,str) and text.strip(),'empty text')
    file,tau=check_student(Path(model),Path(vocab))
    encoded=Codec(Path(vocab)/'vocab.txt').encode(text)
    require(2<len(encoded[0])<=512,'segment with LCA first')
    z,greedy,y,_=predictions(session(file),[encoded],tau,False)
    return dict(entities=entities(encoded,y[0]),labels=y[0],logits=z[0],status='REVIEW_REQUIRED',
                original=entities(encoded,greedy[0]),disagreements=[i for i in range(1,len(y[0])-1)
                if y[0][i]!=greedy[0][i]])


def brief(values):
    return dict(p50_ms=float(np.median(values)),p95_ms=float(np.percentile(values,95)),
                total_ms=sum(values),n=len(values))


def fixture(inputs):
    digest=sha(inputs)
    if digest==FROZEN:
        return dict(second=False,inputs=FROZEN,docs=59)
    cfg=load(HERE/'results/second-lock.json')
    if digest!=cfg['inputs']:
        cfg=load(HERE/'results/third-lock.json')
    require(digest==cfg['inputs'],'holdout input digest')
    return cfg


def evaluate(root,arm,inputs,out):
    lock=fixture(inputs)
    if arm=='teacher':
        verify(root)
        path,tau=root/MODEL,1.
    else:
        path,tau=check_student(Path(arm),root)
    out.mkdir(mode=0o700)
    rows=[json.loads(line) for line in inputs.read_text().splitlines()]
    require(all(set(x)=={'text','id'} for x in rows),'unexpected fields')
    tok=Codec(root/'vocab.txt')
    t=time.perf_counter()
    encoded=[tok.encode(x['text']) for x in rows]
    pre=time.perf_counter()-t
    sizes=list(map(lambda r:len(r[0]),encoded))
    require(max(sizes)<=512,'segment first')
    import onnxruntime
    t=time.perf_counter()
    s=session(path)
    load_s=time.perf_counter()-t
    for _ in range(3):
        run(s,[encoded[0][0]])
    pred_ns=[]
    cpu=time.process_time()
    z,greedy,labels,decode_time=predictions(s,encoded,tau,arm=='teacher')
    diff=0
    solo=[]
    for iteration in range(3):
        for i,(ids,offsets) in enumerate(encoded):
            t=time.perf_counter_ns()
            single=run(s,[ids])[0]
            pred_ns.append(time.perf_counter_ns()-t)
            if iteration==0:
                diff+=int(np.sum(z[i].argmax(-1)[1:-1]!=single.argmax(-1)[1:-1]))
                solo.append(single)
    times=[]
    for iteration in range(3):
        t=time.perf_counter()
        for i in range(0,len(encoded),16):
            run(s,[x[0] for x in encoded[i:i+16]])
        times.append(1000*(time.perf_counter()-t))
    cpu=time.process_time()-cpu
    with (out/'pred.jsonl').open('x') as f:
        for i,row in enumerate(rows):
            f.write(json.dumps(dict(id=row['id'],labels=labels[i],greedy=greedy[i],
                entities=entities(encoded[i],labels[i]),argmax_entities=entities(encoded[i],greedy[i])),
                ensure_ascii=False,separators=(',',':'))+'\n')
    np.savez(out/'raw.npz',scores=np.concatenate(z),sizes=sizes,solo=np.concatenate(solo))
    save(out/'cost.json',dict(ort=onnxruntime.__version__,cpu_threads=2,model_sha256=sha(path),bytes=path.stat().st_size,
         raw_sha256=sha(out/'raw.npz'),pred_sha256=sha(out/'pred.jsonl'),inputs_sha256=lock['inputs'],decoder_sha256=sha(HERE/'viterbi.ts') if arm!='teacher' else None,
         tokens=sum(sizes)-2*len(sizes),docs=len(rows),longest=max(sizes),tau=tau,tokenization_ms=1000*pre,
         load_ms=1000*load_s,batch16_59_docs=brief(times),single=brief([v/1e6 for v in pred_ns]),cpu_s=cpu,
         batch_vs_single_argmax_differences=diff,ts_process_decode_ms=decode_time*1000 if arm!='teacher' else None,
         rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
         node_peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))


if __name__=='__main__':
    root,arm,inputs,out=sys.argv[1:]
    os.umask(0o077)
    evaluate(Path(root),arm,Path(inputs),Path(out))
