"""Post-freeze failure audit. Reuses Round 1 diagnostics on persisted signals only."""
import gzip,json,sys
from pathlib import Path
from collections import defaultdict,Counter
import numpy as np
from codec import Codec
from models import explicit
from judge import check,compact
from predict import R4,BLIND,OLD
from relations import conflicts,distances
from evaluate import triples,project,logp
from teacher import require,save,sha,load,feeds


def weights(base,arm):
    if arm in ('tune','rows'):
        f=OLD/arm
    else:
        f=base/'models'/arm
        if not (f/'weights.npz').exists():
            f=base/'rebuild'/arm
    p=f/'weights.npz'
    require(sha(p)==load(f/'manifest.json')['weights_sha256'],'coefficient digest')
    with np.load(p,allow_pickle=False) as z:
        return dict(z)


def swaps(w,batch,rows,cols,y,t,z):
    # Same eligibility and deterministic first other document donor as ner/relations.py.
    ids=batch['input_ids'][rows,cols]
    labels=t.argmax(1)
    pool=defaultdict(list)
    for i,v in enumerate(ids):
        if labels[i]==y[i]:
            pool[v].append(i)
    ab=[(i,next((j for j in vs if labels[i]!=labels[j] and rows[i]!=rows[j]),None))
        for vs in pool.values() for i in vs]
    a,b=np.asarray([(i,j) for i,j in ab if j is not None]).T
    stages={}
    def record(k,u):
        stages[k]=u[rows,cols].copy()
        return u
    orig=explicit(w,batch,record)[rows,cols]
    err=float(abs(orig-z).max())
    require(err<1e-4 and np.array_equal(orig.argmax(1),z.argmax(1)),'ONNX reproduction')
    before=orig[a].argmax(1)
    layers={}
    after=[]
    for k,pts in stages.items():
        pts[pts==0]=0.
        keys=[u.tobytes() for u in pts]
        out=[]
        for j in range(0,len(a),32):
            ix=a[j:j+32]
            subset={name:u[rows[ix]] for name,u in batch.items()}
            indices=np.arange(len(ix)),cols[ix]
            def intervene(layer,u):
                if k==layer:
                    u[indices]=pts[b[j:j+32]]
                return u
            out.extend(explicit(w,subset,intervene)[indices])
        pred=np.asarray(out).argmax(1)
        distinct=(pts[a]!=pts[b]).any(1)
        change=before!=pred
        require(not (change&~distinct).any(),'self control')
        layers[k]=dict(gold=conflicts(keys,y),teacher=conflicts(keys,labels),distinct=int(distinct.sum()),
                       changed=int(change.sum()),to_donor=int((change&(pred==labels[b])).sum()))
        after.append(pred)
    traces=np.column_stack((rows[a],cols[a],rows[b],cols[b],labels[a],labels[b],before,*after))
    return dict(formula_max_error=err,positions=len(y),pairs=len(a),layer_order=list(stages),
         id_only=conflicts(ids,y),layers=layers,traces=traces.tolist(),
         raw={**distances(y,t,z),'brier':float(((np.exp(logp(z.astype(float)))-np.eye(7)[y])**2).sum(1).mean())})


def support(w,docs,enc,ts):
    seen=w['emb.weight'].any(1)
    rows=[]
    for d,(ids,offset),v in zip(docs,enc,ts,strict=True):
        g=triples(d,len(d['text']))
        pred=triples(v['direct'],len(d['text']))
        candidate=triples(v['projected'],len(d['text']))
        miss=g-pred
        unseen={j for j in range(1,len(ids)-1) if not seen[ids[j]]}
        def touches(a,b):
            return any(offset[j][0]<b and a<offset[j][1] for j in unseen)
        rows.append(dict(tokens=len(ids)-2,uncovered=len(unseen),entities=len(g),
             uncovered_gold=sum(touches(a,b) for a,b,k in g),missed=len(miss),
             uncovered_miss=sum(touches(a,b) for a,b,k in miss),
             lost_after_pipeline=len((g&pred)-candidate),gained_after_pipeline=len((g&candidate)-pred),
             purity_rejected=v['projected']['meta']['purityRejected'],
             merged=v['projected']['meta']['continuationMerged']))
    return dict(sum((Counter(r) for r in rows),Counter()),**{k:0 for k in rows[0] if all(not r[k] for r in rows)})


def paired(logs,src):
    # Exploratory paired document bootstrap, not a population guarantee.
    n=len(logs[src])
    ix=np.random.default_rng(42023).integers(n,size=(10000,n))
    def draw(x):
        def stats(r):
            g,p=({tuple(a) for a in r[k]} for k in ('gold','direct'))
            return [2*len(g&p),len(g)+len(p)]
        a,b=np.array([stats(r) for r in x])[ix].sum(axis=1).T
        return a/b
    selected=draw(logs[src])
    return {k:np.percentile(selected-draw(v),[2.5,50,97.5]).tolist() for k,v in logs.items() if k!=src}


def actions(logs,arm):
    stats={}
    for name in ['natural','all']:
        actual=Counter()
        for s,t in zip(logs[arm],logs['teacher'],strict=True):
            if name!='all' and not s['group'].startswith(name+'/'):
                continue
            diff=set(s['mask_errors'])
            ref=set(t['mask_errors'])
            actual['shared_extra']+=len(diff&ref)
            actual['new_extra']+=len(diff-ref)
            actual['teacher_only_extra']+=len(ref-diff)
            for j in diff:
                hits=[x for x in s['actions'] if x['start']<=j<x['end'] and x['action']!='keep']
                require(len(hits)==1,'disposition')
                x=hits[0]
                actual[x['provenance']+'/'+x['type']]+=1
            for a,b,k in s['target']:
                e=sum(a<=j<b for j in s['leaks'])
                if e:
                    actual['leak_positions_including_newline/'+k]+=e
        stats[name]=dict(actual)
    return stats


def main(root,base,out):
    docs,ts,costs=check(root,base,'blind','blindrun',BLIND)
    tok=Codec(root/'vocab.txt')
    enc=[tok.encode(d['text']) for d in docs]
    tags=[project(x,triples(d,len(d['text']))) for x,d in zip(enc,docs,strict=True)]
    valid=[i for i,t in enumerate(tags) if t is not None]
    y=np.concatenate([tags[i] for i in valid])
    batch=feeds([enc[i][0] for i in valid])
    rows,cols=np.array([(j,k) for j,i in enumerate(valid) for k in range(1,len(enc[i][0])-1)]).T
    def emitted(a):
        with np.load(base/'blindrun'/a/'raw.npz',allow_pickle=False) as z:
            series=np.split(z['direct'],z['direct_sizes'].cumsum()[:-1])
            return np.concatenate([series[i][1:-1] for i in valid])
    t=emitted('teacher')
    ids=[docs[i]['id'] for i in valid]
    logs=json.loads(gzip.decompress((R4/'blind/cases.json.gz').read_bytes()))
    result=dict(ids=ids,teacher_brier=float(((np.exp(logp(t.astype(float)))-np.eye(7)[y])**2).sum(1).mean()),
                paired_difference=paired(logs,'lex-8'),actions={},models={})
    traces={}
    for arm in BLIND[2:]:
        w=weights(base,arm)
        x=swaps(w,batch,rows,cols,y,t,emitted(arm))
        x['support']=support(w,docs,enc,ts[arm])
        traces[arm]=x.pop('traces')
        result['models'][arm]=x
        result['actions'][arm]=actions(logs,arm)
        print(arm,x['positions'],x['pairs'],[(k,l['gold']['minimum_errors'],l['to_donor'])
                        for k,l in x['layers'].items()],flush=True)
    compact(out/'swaps.json.gz',traces)
    save(out/'diagnosis.json',result)


if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
