"""Local hash-pinned NER. No network or customer inputs."""
import hashlib
import json
from pathlib import Path
import sys
import time
import numpy as np

COMMIT='d00f7a3f72add414946a770724993a7ca4ad2f58'
MANIFEST='e0caabe5742ea00f446522f9cafd2e72112c6dd88669217413343485c06b2de0'
MODEL='model_int8pc.onnx'
SHA='22182b3d3b7230ddd0a52eb4762a091466ca0493caa6e4547b465d43fde0546f'
LABELS=['O','B-PER','I-PER','B-ORG','I-ORG','B-address','I-address']


def sha(p):
    with Path(p).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def load(p):
    return json.loads(Path(p).read_bytes())


def save(p,obj):
    with Path(p).open('x') as f:
        json.dump(obj,f,ensure_ascii=False,indent=2,sort_keys=True,allow_nan=False)
        f.write('\n')


def verify(d):
    m=d/'manifest.json'
    require(sha(m)==MANIFEST,'manifest')
    a=load(m)
    require(a['files'][MODEL]==dict(sha256=SHA,bytes=152835832),'teacher ID')
    for name,meta in a['files'].items():
        p=d/name
        require(p.is_file() and p.stat().st_size==meta['bytes'] and sha(p)==meta['sha256'],name)
    v=(d/'vocab.txt').read_text().rstrip('\n').split('\n')
    cfg=load(d/'config.json')
    require(len(v)==cfg['vocab_size']==21128 and all(v[i]==w for w,i in a['tokenizer']['special_tokens'].items()),'vocab')
    require(cfg['id2label']==a['labels']['id2label']=={str(i):s for i,s in enumerate(LABELS)},'BIO')
    return a


def session(file,threads=2):
    import onnxruntime as ort
    o=ort.SessionOptions()
    o.intra_op_num_threads=threads
    o.inter_op_num_threads=1
    o.add_session_config_entry('session.intra_op.allow_spinning','0')
    return ort.InferenceSession(str(file),sess_options=o,providers=['CPUExecutionProvider'])


def feeds(batch):
    lengths=np.array(list(map(len,batch)))
    require(2<=lengths.min() and lengths.max()<=512,'window length')
    ids=np.zeros((len(batch),int(lengths.max())),dtype=np.int64)
    for i,row in enumerate(batch):
        ids[i,:len(row)]=row
    return dict(input_ids=ids,token_type_ids=np.zeros_like(ids),
                attention_mask=(np.arange(ids.shape[1])[None,:]<lengths[:,None]).astype(np.int64))


def run(s,batch):
    x=feeds(batch)
    logits=s.run(None,{v.name:x[v.name] for v in s.get_inputs()})[0]
    require(logits.shape==x['input_ids'].shape+(7,) and np.isfinite(logits).all(),'logits')
    return [z[:len(row)].copy() for z,row in zip(logits,batch,strict=True)]


def probe(d,dest):
    import onnx,onnxruntime
    from onnx import numpy_helper
    from collections import Counter
    a=verify(d)
    vocab=(d/'vocab.txt').read_text().rstrip('\n').split('\n')
    # New synthetic development probe. Single CJK tokens only. Never scored.
    sentence='申请人傅清禾任职于星湾绘图有限公司住所在宁波市松澜路八号'
    ids=[101]+[vocab.index(c) for c in sentence]+[102]
    t=time.perf_counter()
    s=session(d/MODEL)
    init=time.perf_counter()-t
    t=time.perf_counter()
    z=run(s,[ids])[0]
    elapsed=time.perf_counter()-t
    g=onnx.load(str(d/MODEL),load_external_data=False).graph
    weights={}
    tensors={}
    for q in g.initializer:
        arr=numpy_helper.to_array(q)
        item=dict(shape=list(arr.shape),dtype=str(arr.dtype),sha256=hashlib.sha256(arr.tobytes()).hexdigest())
        tensors[q.name]=item
        if 'classifier' in q.name or 7 in arr.shape or 'word_embeddings' in q.name:
            weights[q.name]=item|dict(first=arr.ravel()[:7].tolist())
    out=dict(commit=COMMIT,manifest=MANIFEST,release=a['modelReleaseTag'],files=a['files'],
             ort=onnxruntime.__version__,onnx=onnx.__version__,provider=s.get_providers(),load_s=init,
             forward_s=elapsed,inputs={v.name:[v.type,v.shape] for v in s.get_inputs()},
             outputs={v.name:[v.type,v.shape] for v in s.get_outputs()},nodes=dict(Counter(n.op_type for n in g.node)),
             tensor_count=len(tensors),weights=weights,synthetic_ids=ids,logits=z.tolist(),
             predicted=[LABELS[i] for i in z.argmax(-1)],probe_only=True)
    dest.mkdir(mode=0o700)
    save(dest/'probe.json',out)
    save(dest/'tensor-index.json',tensors)
    print(out['inputs'],out['outputs'],out['tensor_count'],out['nodes'])
    print([(k,x['shape'],x['first'][:3]) for k,x in weights.items()][:12])
    print(z[4:6].tolist(),out['predicted'],init,elapsed)
    print([(n.op_type,list(n.input),list(n.output)) for n in g.node[-6:]])


if __name__=='__main__':
    probe(*map(Path,sys.argv[1:]))
