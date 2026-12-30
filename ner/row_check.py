"""Audit exact changed coefficients and replay targeted, nonblind counterexamples."""
from pathlib import Path
import sys
import numpy as np
from collision import HERE,PAIRS,CONTEXTS
from teacher import sha,load,save,require,session,run
from infer import check_student,vit
from codec import Codec,decode
from row_data import generate


def check(root,asset,out):
    parent=HERE/'results/tune'
    child=HERE/'results/rows'
    require(sha(child/'manifest.json')==sha(asset/'manifest.json'),'frozen model')
    path,tau=check_student(asset,root)
    with np.load(parent/'weights.npz',allow_pickle=False) as a,np.load(child/'weights.npz',allow_pickle=False) as b:
        other_tensors=len(a.files)-1
        require(a.files==b.files,'parameter names')
        for k in a.files:
            if k!='emb.weight':
                require(a[k].tobytes()==b[k].tobytes(),'changed layer')
        before,after=a['emb.weight'],b['emb.weight']
    changed=(before!=after).any(axis=1)
    require(not before[changed].any() and int(changed.sum())==load(child/'train.json')['changed_rows'],'row identity')
    tok=Codec(root/'vocab.txt')
    s=session(path)
    probes,_=generate(root)
    exposure=sum(any(term in x for x in probes) for pair in PAIRS for term in pair)
    traces=[]
    for c,(prefix,suffix) in enumerate(CONTEXTS):
        xs=[tok.encode(prefix+term+suffix) for pair in PAIRS for term in pair]
        ids=[a for a,b in xs]
        z=run(s,ids)
        ys=vit([dict(id=i,ids=row,z=v.tolist(),tau=tau) for i,(row,v) in enumerate(zip(ids,z))])
        def spans(i):
            return [(d['start'],d['end'],d['label']) for d in decode(ys[i],xs[i][1],token_ids=ids[i])]
        for j in range(len(PAIRS)):
            i=2*j
            a,b=spans(i),spans(i+1)
            traces.append(dict(context=c,pair=j,logits_differ=bool((z[i]!=z[i+1]).any()),
                       outputs_differ=a!=b,both_right=a==[(len(prefix),len(prefix)+2,'PER')] and not b,
                       left=a,right=b))
    result=dict(changed_rows=int(changed.sum()),nonzero_before=int(before.any(1).sum()),
                nonzero_after=int(after.any(1).sum()),unchanged_other_tensors=other_tensors,
                term_surfaces_in_probe_corpus=exposure,model=sha(path),pairs=len(traces),
                **{k:sum(t[k] for t in traces) for k in ('logits_differ','outputs_differ','both_right')})
    print(result)
    save(out,dict(**result,traces=traces))


if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
