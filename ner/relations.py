"""Read-only post-fit test of information lost by the center code. No labels reach training."""
from collections import Counter,defaultdict
from pathlib import Path
import sys
import numpy as np
from teacher import load,sha,require,save,feeds,SHA
from export import formula
from evaluate import HERE,EXPECTED,read,Codec,project,triples,logp


def conflicts(keys,y):
    c=defaultdict(Counter)
    for k,label in zip(keys,y,strict=True):
        c[k][int(label)]+=1
    return dict(groups=len(c),mixed=sum(len(v)>1 for v in c.values()),
                minimum_errors=sum(sum(v.values())-max(v.values()) for v in c.values()))


def distances(actual,t,q):
    y=np.eye(7)[actual]
    a,b=np.exp(logp(t.astype(float))),np.exp(logp(q.astype(float)))
    err=lambda p,r:np.abs(p-r).sum(axis=1)
    wrong=t.argmax(1)!=actual
    same=q.argmax(1)==t.argmax(1)
    return dict(mean_l1_qt=float(err(b,a).mean()),mean_l1_ty=float(err(a,y).mean()),
                mean_l1_qy=float(err(b,y).mean()),mean_l2_squared_qt=float(np.square(a-b).sum(1).mean()),
                teacher_errors=int(wrong.sum()),same_error=int((wrong&same).sum()),
                repaired=int((wrong&(q.argmax(1)==actual)).sum()),
                other_error=int((wrong&~same&(q.argmax(1)!=actual)).sum()),
                introduced=int((~wrong&~same).sum()))


def analyze(arm,batch,pos,actual,t,z):
    folder=HERE/'results'/arm
    meta=load(folder/'manifest.json')
    require(sha(folder/'weights.npz')==meta['weights_sha256'],'weights')
    with np.load(folder/'weights.npz',allow_pickle=False) as f:
        w=dict(f)
    rows,cols=pos.T
    ids=batch['input_ids'][rows,cols]
    y=t.argmax(1)
    stages={}
    def observe(name,x):
        stages[name]=x
        return x
    baseline=formula(w,batch,observe)[rows,cols]
    diff=float(abs(baseline-z).max())
    require(diff<1e-4 and np.array_equal(baseline.argmax(1),z.argmax(1)),'ORT witness')
    # One directed donor per eligible position. Never select on student correctness.
    choices=defaultdict(list)
    for i,k in enumerate(ids):
        if actual[i]==y[i]:
            choices[k].append(i)
    pairs=[(i,next((j for j in group if y[i]!=y[j] and rows[i]!=rows[j]),None))
           for group in choices.values() for i in group]
    pairs=[(i,j) for i,j in pairs if j is not None]
    require(pairs,'no distinct contexts')
    a,b=np.asarray(pairs).T
    before=baseline[a].argmax(1)
    outcomes={}
    evidence=[]
    for name,x in stages.items():
        point=x[rows,cols].copy()
        point[point==0]=0. # canonicalize signed zero
        keys=[u.tobytes() for u in point]
        orig=point[a]
        donor=point[b]
        after=[]
        for i in range(0,len(a),32):
            selected=a[i:i+32]
            idx=rows[selected]
            local={k:v[idx] for k,v in batch.items()}
            ix=(np.arange(len(idx)),cols[selected])
            def swap(layer,u):
                if layer==name:
                    u[ix]=donor[i:i+32]
                return u
            after.extend(formula(w,local,swap)[ix])
        new=np.asarray(after)
        new_id=new.argmax(1)
        changed=(new_id!=before)
        pulled=changed&(new_id==y[b])
        distinct=(orig!=donor).any(1)
        require(not (changed&~distinct).any(),'unstable control')
        outcomes[name]=dict(center_to_gold=conflicts(keys,actual),center_to_teacher=conflicts(keys,y),
             distinct_codes=int(distinct.sum()),changed_class=int(changed.sum()),
             followed_donor=int(pulled.sum()),centered_logit_delta_gt_1e_4=int(
              (np.max(np.abs((new-baseline[a])-(new-baseline[a]).mean(1,keepdims=True)),1)>1e-4).sum()))
        evidence.append(new_id)
    # Numeric indices into the document subset only. No input text or model vectors.
    traces=[dict(receiver=pos[i].tolist(),donor=pos[j].tolist(),targets=[int(y[i]),int(y[j])],
                 before=int(before[k]),after=[int(x[k]) for x in evidence]) for k,(i,j) in enumerate(pairs)]
    return dict(raw=distances(actual,t,z),formula_max_error=diff,points=len(y),pairs=len(a),
                id_only=conflicts(ids,actual),layers=outcomes,stage_order=list(stages),traces=traces)


def main(root,holdout,trial,out):
    require(sha(holdout/'holdout.jsonl')==EXPECTED,'sealed data')
    docs=read(holdout/'holdout.jsonl')
    tok=Codec(root/'vocab.txt')
    entries=[tok.encode(d['text']) for d in docs]
    targets=[project(enc,triples(d,len(d['text']))) for enc,d in zip(entries,docs,strict=True)]
    ix=[i for i,d in enumerate(docs) if d['group'].startswith('new/') and targets[i] is not None]
    batch=feeds([entries[i][0] for i in ix])
    actual=np.concatenate([targets[i] for i in ix])
    pos=np.array([(j,k) for j,i in enumerate(ix) for k in range(1,len(entries[i][0])-1)])
    def unpack(arm):
        p=trial/arm
        m=load(p/'cost.json')
        pin=SHA if arm=='teacher' else load(HERE/'results'/arm/'manifest.json')['files']['s1.onnx']['sha256']
        require(sha(p/'raw.npz')==m['raw_sha256'] and m['model_sha256']==pin,'model receipt')
        with np.load(p/'raw.npz',allow_pickle=False) as r:
            z=np.split(r['scores'],np.cumsum(r['sizes'])[:-1])
        return np.concatenate([z[i][1:-1] for i in ix])
    t=unpack('teacher')
    result={'doc_ids':[docs[i]['id'] for i in ix]}
    for arm in ['mix','mask','matched','silver']:
        result[arm]=a=analyze(arm,batch,pos,actual,t,unpack(arm))
        print(arm,a['points'],a['pairs'],[(k,v['center_to_gold']['minimum_errors'],v['followed_donor'])
                                        for k,v in a['layers'].items()])
    save(out,result)


if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
