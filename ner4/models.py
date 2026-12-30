"""Extend the pinned S1 exporter by one d=8 residual block. CPU inference has no Torch dependency."""
import sys,copy,os
from pathlib import Path
import numpy as np
import onnx
from onnx import helper as H
from export import graph,formula,temperature
from teacher import feeds,sha,load,save,require,session,run
from codec import Codec
from infer import check_student
import gold

HERE=Path(__file__).resolve().parent
OLD=HERE.parent/'ner/results'


def build(w,path):
    graph(w,path)
    if 'depth.3.weight' not in w:
        return
    m=onnx.load(path)
    nodes=list(m.graph.node)
    start=next(i for i,n in enumerate(nodes) if n.name=='depth.2.in')
    end=next(i for i,n in enumerate(nodes) if n.name=='H3')+1
    def rename(s):
        return {'H3':'H4','H2':'H3'}.get(s,s.replace('depth.2','depth.3').replace('point.2','point.3'))
    block=copy.deepcopy(nodes[start:end])
    for node in block:
        node.name=rename(node.name)
        for names in [node.input,node.output]:
            for j,k in enumerate(names):
                names[j]=rename(k)
        if node.op_type=='Conv':
            for a in node.attribute:
                if a.name in ('pads','dilations'):
                    a.ints[:]=[8]*len(a.ints)
    for node in nodes[end:]:
        for j,k in enumerate(node.input):
            if k=='H3':
                node.input[j]='H4'
    del m.graph.node[:]
    m.graph.node.extend(nodes[:end]+block+nodes[end:])
    onnx.checker.check_model(m)
    path.write_bytes(m.SerializeToString())


def explicit(w,x,observe=lambda k,v:v):
    def hook(name,h):
        h=observe(name,h)
        if name=='H3' and 'depth.3.weight' in w:
            mask=(x['attention_mask']*(1-x['token_type_ids']))[:,:,None].astype(np.float32)
            p=np.pad(h,((0,0),(8,8),(0,0)))
            u=w['depth.3.bias']+sum(w['depth.3.weight'][:,0,j]*p[:,j*8:j*8+h.shape[1]] for j in range(3))
            h=mask*(h+np.maximum(u@w['point.3.weight'].T+w['point.3.bias'],0))
            h=observe('H4',h)
        return h
    return formula(w,x,observe=hook)


def make(root,src,out,epoch):
    t=load(src/'train.json')
    p=src/(str(epoch)+'.npz')
    require(sha(p)==t['log'][epoch-1]['sha256'],'trained parameters')
    with np.load(p,allow_pickle=False) as arrays:
        w=dict(arrays)
    require(all(np.isfinite(v).all() for v in w.values()),'nonfinite')
    out.mkdir(mode=0o700)
    path=out/'s1.onnx'
    build(w,path)
    rows=list(gold.project(Codec(root/'vocab.txt'),gold.CAL))
    x=feeds([i for i,y in rows])
    s=session(path)
    z=s.run(None,x)[0]
    delta=float(abs(z-explicit(w,x)).max())
    require(delta<1e-4,'formula')
    for i,(ids,y) in enumerate(rows):
        a=run(s,[ids])[0]
        require(np.array_equal(a.argmax(1),z[i,:len(ids)].argmax(1)),'padding shift')
    logits=np.concatenate([z[i,1:len(a)-1] for i,(a,y) in enumerate(rows)])
    target=np.concatenate([y[1:-1] for a,y in rows])
    m=load(OLD/'tune/manifest.json')
    m.update(asset_id='ner4-'+src.name+'-'+str(epoch),weights_sha256=sha(p),formula_max_error=delta,
             parameter_count=sum(v.size for v in w.values()),width=w['emb.weight'].shape[1],
             receptive_field=31 if 'depth.3.weight' in w else 15,**temperature(logits,target))
    m['files']['s1.onnx']=dict(bytes=path.stat().st_size,sha256=sha(path))
    save(out/'manifest.json',m)
    check_student(out,root)
    print(out,delta,m['tau_cal'],m['files']['s1.onnx']['bytes'],flush=True)


if __name__=='__main__':
    os.umask(0o077)
    root,src,dest=map(Path,sys.argv[1:4])
    last=load(src/'train.json')['epochs']
    for epoch in (2,5,last):
        make(root,src,dest/(src.name+'-'+str(epoch)),epoch)
