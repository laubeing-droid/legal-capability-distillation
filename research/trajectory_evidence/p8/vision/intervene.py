"""Separate post-test diagnostic. Usage: python -IB intervene.py SOURCE.onnx PREVIOUS_RUN/params"""
import hashlib, json, os, sys
from pathlib import Path
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1")
import numpy as np
import onnx
import onnxruntime as ort
from PIL import Image

home = Path(__file__).resolve().parent
src, params = map(Path, sys.argv[1:])
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(src.read_bytes()) == "65c57ba21957e6e364baca1f94ead350cd341aa45f00a51f827305c3eb260d2b"
manifest = json.loads((home/"results/build.json").read_text())
for key in ("trunk.onnx","heads.npz"):
    assert sha((params/key).read_bytes()) == manifest["files"][key][1]
opts = ort.SessionOptions()
opts.intra_op_num_threads = opts.inter_op_num_threads = 1

def session(x):
    return ort.InferenceSession(x, sess_options=opts, providers=["CPUExecutionProvider"])

trunk = session(str(params/"trunk.onnx"))
source = onnx.load(src, load_external_data=False)
g = source.graph
names = {v.name:v for v in g.initializer}
hidden = g.node[908].output[0]
weights = dict(np.load(params/"heads.npz", allow_pickle=False))
used = set()
for i in (909,917):
    assert g.node[i].input[0] == hidden
    for j in [i,i+3,i+6]:
        for k,label in ((g.node[j].input[1],"w"),(g.node[j+1].input[0],"b")):
            assert k not in used
            used.add(k)
            assert np.array_equal(onnx.numpy_helper.to_array(names[k]),weights[label+str(j)])
body = onnx.helper.make_graph(list(g.node[909:]),"held-out-tail",
    [onnx.helper.make_tensor_value_info(hidden,onnx.TensorProto.FLOAT,[1,100,192])],
    list(g.output),initializer=[names[k] for k in sorted(used)])
tail = onnx.helper.make_model(body, opset_imports=list(source.opset_import), ir_version=source.ir_version)
onnx.checker.check_model(tail)
ref = session(tail.SerializeToString())

def branch(z,i,remove=None):
    for j in [i,i+3,i+6]:
        w,b = weights["w"+str(j)],weights["b"+str(j)]
        if j == i+6:
            before = z.copy()
            if remove is not None:
                z = z.copy()
                z[:,remove] = 0
        if j == i:
            z = z@w+b
        else:
            cols = np.flatnonzero(np.any(z>0,axis=0))
            z = z[:,cols]@w[cols,:]+b
        if j < i+6:
            z = np.maximum(z,0)
    return (z if i==909 else 1/(1+np.exp(-z))), before

def join(c,b):
    return np.concatenate((c,b),axis=1)

sealed = np.load(home/"results/circuit0.npy",allow_pickle=False)
memo = {}
facts = []
for page in [2,3]:
    arr = np.asarray(Image.open(home/f"set/inputs/{page:02d}.png"),dtype=np.float64)
    z, = trunk.run(None,{"pixel_values":((arr/255.-.456)/.224).astype(np.float32)[None,None]})
    z.setflags(write=False)
    raw = np.concatenate(ref.run(None,{hidden:z}),axis=2)[0]
    c,h = branch(z[0],909)
    b,_ = branch(z[0],917)
    y = join(c,b)
    assert np.array_equal(y,sealed[page])
    err = np.abs(y.astype(float)-raw)
    assert err[:,:2].max() <= .001 and 640*err[:,2:].max() <= .25
    memo[page] = z[0],c,h,b
    facts.append(dict(page=page,shared_sha256=sha(z.tobytes()),reassembled_sha256=sha(y.tobytes()),
                      logits=float(err[:,:2].max()),px=float(640*err[:,2:].max())))
z,c,h,b = memo[2]
# Intervention rule is confined to the class branch. No label or truth mask.
q = int((c[:,0]-c[:,1]).argmax())
w = weights["w915"]
impact = h[q].astype(float)*(w[:,0].astype(float)-w[:,1])
unit = int(abs(impact).argmax())
patched,_ = branch(z,909,unit)
b2,_ = branch(z,917)
margin = lambda arr: float(arr[q,0])-float(arr[q,1])
delta = margin(c)-margin(patched)
assert np.array_equal(b2,b) and abs(delta-impact[unit]) < 1e-4 and abs(delta)>1e-4
assert np.array_equal(join(branch(z,909)[0],b2),sealed[2])
# Mixing contexts loses the paired read contract, even with shape-correct ports.
mixed = join(memo[3][1],b2)
assert not np.array_equal(mixed,sealed[2]) and not np.array_equal(mixed,sealed[3])
row = dict(pages=facts,disjoint_initializers=len(used),query=q,removed_unit=unit,
    old_margin=margin(c),intervened_margin=margin(patched),predicted_change=float(impact[unit]),
    changed_logits=int(np.count_nonzero(patched!=c)),changed_box_values=int(np.count_nonzero(b!=b2)),
    restoration="bitwise",wrong_context_margin=margin(mixed[:,:2]),
    different_from_each=[int(np.count_nonzero(mixed!=sealed[i])) for i in (2,3)])
print(json.dumps(row,sort_keys=True,indent=2))
