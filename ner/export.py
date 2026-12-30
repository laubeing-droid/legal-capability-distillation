"""S1 static graph from explicit named float matrices. No training dependency."""
from pathlib import Path
import sys
import numpy as np
import onnx
from onnx import TensorProto as T, helper as H, numpy_helper as NH
import gold
from codec import Codec
from teacher import verify,load,sha,save,run,session,require,LABELS,feeds,SHA

NAME='s1.onnx'


def graph(w,out):
    parameters=[NH.from_array(v,k) for k,v in w.items()]
    parameters += [NH.from_array(np.array([2],dtype=np.int64),'axis'),
                   NH.from_array(np.array(1,dtype=np.int64),'one')]
    nodes=[]
    def emit(op,name,*args,**attrs):
        nodes.append(H.make_node(op,list(args),[name],name=name,**attrs))
        return name
    def linear(x,k):
        v=emit('Transpose',k+'.T',k+'.weight',perm=[1,0])
        return emit('Add',k+'.affine',emit('MatMul',k+'.mm',x,v),k+'.bias')
    def tensor(name,tp,dims):
        return H.make_tensor_value_info(name,tp,dims)
    ins=[tensor(k,T.INT64,['batch','seq']) for k in ('input_ids','attention_mask','token_type_ids')]
    m=emit('Sub','segment','one','token_type_ids')
    m=emit('Mul','valid','attention_mask',m)
    m=emit('Cast','floatmask',m,to=T.FLOAT)
    m=emit('Unsqueeze','mask',m,'axis')
    x=emit('Gather','E','emb.weight','input_ids',axis=0)
    x=emit('Mul','H0',linear(x,'proj'),m)
    for i,d in enumerate([1,2,4]):
        k='depth.'+str(i)
        u=emit('Transpose',k+'.in',x,perm=[0,2,1])
        u=emit('Conv',k+'.conv',u,k+'.weight',k+'.bias',kernel_shape=[3],group=64,
               pads=[d,d],strides=[1],dilations=[d])
        u=emit('Transpose',k+'.out',u,perm=[0,2,1])
        y=emit('Relu',k+'.relu',linear(u,'point.'+str(i)))
        x=emit('Mul','H'+str(i+1),emit('Add',k+'.residual',x,y),m)
    for k in ('h1','h2'):
        x=emit('Relu',k+'.relu',linear(x,k))
    emit('Mul','logits',linear(x,'out'),m)
    g=H.make_graph(nodes,'S1',ins,[tensor('logits',T.FLOAT,['batch','seq',7])],parameters)
    model=H.make_model(g,opset_imports=[H.make_opsetid('',17)],ir_version=9)
    onnx.checker.check_model(model)
    out.write_bytes(model.SerializeToString())


def formula(w,inputs,observe=lambda name,x:x):
    """NumPy cross-check of the exact formula, without an ONNX execution provider."""
    m=(inputs['attention_mask']*(1-inputs['token_type_ids']))[:,:,None].astype(np.float32)
    def lin(x,k):
        return x@w[k+'.weight'].T + w[k+'.bias']
    x=m*lin(w['emb.weight'][inputs['input_ids']],'proj')
    x=observe('H0',x)
    for i,d in enumerate([1,2,4]):
        k='depth.'+str(i)
        a=np.pad(x,((0,0),(d,d),(0,0)))
        u=w[k+'.bias']+sum(w[k+'.weight'][:,0,j]*a[:,j*d:j*d+x.shape[1]] for j in range(3))
        x=m*(x+np.maximum(lin(u,'point.'+str(i)),0))
        x=observe('H'+str(i+1),x)
    for name in ('h1','h2'):
        x=observe(name,np.maximum(lin(x,name),0))
    return m*lin(x,'out')


def temperature(z,t):
    # Convex in inverse temperature. Calibrate only on CAL, never on dev or holdout.
    z=z.astype(np.float64)
    def nll(inv):
        a=z*inv
        return float(np.mean(np.logaddexp.reduce(a,axis=1)-a[np.arange(len(t)),t]))
    lo,hi=.05,5.
    for _ in range(60):
        mid=(lo+hi)/2
        p=np.exp(mid*(z-z.max(1,keepdims=True)))
        grad=((p*z).sum(1)/p.sum(1)-z[np.arange(len(t)),t]).mean()
        if grad>0:
            hi=mid
        else:
            lo=mid
    inv=(lo+hi)/2
    return dict(tau_cal=1/inv,cal_tokens=len(t),before=nll(1),after=nll(inv))


def export(root,run_dir,dest):
    a=verify(root)
    r=load(run_dir/'train.json')
    pars=run_dir/'parameters.npz'
    require(sha(pars)==r['parameters_sha256'],'parameter identity')
    dest.mkdir(mode=0o700)
    w=dict(np.load(pars,allow_pickle=False))
    require(all(np.isfinite(x).all() for x in w.values()),'nonfinite weights')
    np.savez_compressed(dest/'weights.npz',**w)
    graph(w,dest/NAME)
    codec=Codec(root/'vocab.txt')
    rows=list(gold.project(codec,gold.CAL))
    inputs=feeds([i for i,_ in rows])
    x=formula(w,inputs)
    s=session(dest/NAME)
    y=s.run(None,inputs)[0]
    diff=float(abs(x-y).max())
    require(np.allclose(x,y,atol=1e-4,rtol=1e-5),'formula mismatch')
    for i,(ids,tags) in enumerate(rows):
        solo=run(s,[ids])[0]
        require(np.array_equal(solo.argmax(-1),y[i,:len(ids)].argmax(-1)),'padding effect')
    z=np.concatenate([y[i,1:len(ids)-1] for i,(ids,_) in enumerate(rows)])
    target=np.concatenate([t[1:-1] for _,t in rows])
    files={NAME:dict(sha256=sha(dest/NAME),bytes=(dest/NAME).stat().st_size)}
    for name,meta in a['files'].items():
        if name.endswith(('.txt','.json')) and name!='config.json':
            files[name]=meta
    manifest=dict(asset_id='ner-cn-s1-research-'+r['arm']+'-'+str(r['examples']),teacher=SHA,
                  labels=dict(id2label={str(i):v for i,v in enumerate(LABELS)}),model=NAME,
                  files=files,bio_decode='viterbi',profile='experimental-single-segment',
                  max_position_embeddings=512,tokenizer=a['tokenizer'],**temperature(z,target),
                  weights_sha256=sha(dest/'weights.npz'),parameter_count=sum(v.size for v in w.values()),
                  formula_max_error=diff,padding_argmax_checked=len(rows))
    save(dest/'manifest.json',manifest)
    print(dest,files[NAME],diff,manifest['tau_cal'],flush=True)


if __name__=='__main__':
    export(*map(Path,sys.argv[1:]))
