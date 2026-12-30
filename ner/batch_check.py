"""Adjudicate stored batch-vs-solo changes, without re-running or selecting a checkpoint."""
from pathlib import Path
import sys
import numpy as np
from teacher import sha,require,load,save,SHA
from evaluate import read,triples,Codec,HERE,EXPECTED,count,decode


def test(vocab,root,suffix):
    ref=load(HERE/'results'/('holdout'+suffix+'.json'))
    p=root/('holdout'+suffix)/'holdout.jsonl'
    require(sha(p)==ref['holdout_sha256'],'unexpected corpus')
    docs=read(p)
    tok=Codec(vocab/'vocab.txt')
    records={}
    for arm in ['teacher','mix','mask']+(['tune'] if suffix else [])+(['rows'] if suffix=='3' else []):
        folder=root/('trial'+suffix)/arm
        c=load(folder/'cost.json')
        pin=SHA if arm=='teacher' else load(HERE/'results'/arm/'manifest.json')['files']['s1.onnx']['sha256']
        require(c['model_sha256']==pin and c['raw_sha256']==sha(folder/'raw.npz'),'receipt mismatch')
        sets={}
        changes=0
        with np.load(folder/'raw.npz',allow_pickle=False) as r:
            sections=r['sizes'].cumsum()[:-1]
            for i,(d,b,s) in enumerate(zip(docs,np.split(r['scores'],sections),np.split(r['solo'],sections),strict=True)):
                g=d['group'].split('/')[0]
                gold,x,y,changed=sets.setdefault(g,(set(),set(),set(),[]))
                ids,offsets=tok.encode(d['text'])
                n=len(d['text'])
                def items(z):
                    spans=decode(z.argmax(1),offsets,token_ids=ids)
                    return {(i,*u) for u in triples(dict(entities=spans),n)}
                a,m=items(b),items(s)
                x.update(a)
                y.update(m)
                k=int((b.argmax(1)[1:-1]!=s.argmax(1)[1:-1]).sum())
                changes+=k
                gold.update((i,*u) for u in triples(d,n))
                if k:
                    changed.append(dict(id=d['id'],token_changes=k,span_changes=len(a^m)))
        require(changes==c['batch_vs_single_argmax_differences'],'drift count')
        records[arm]={g:dict(argmax_batch=count(t,x),argmax_single=count(t,y),changed=ids)
                      for g,(t,x,y,ids) in sets.items()}
    return records


if __name__=='__main__':
    vocab,root,out=map(Path,sys.argv[1:])
    save(out,{k:test(vocab,root,v) for k,v in [('first',''),('second','2'),('third','3')]})
