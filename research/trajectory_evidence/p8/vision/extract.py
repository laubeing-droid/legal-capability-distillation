"""A fixed, weight-only compiler for the declared grayscale port. No page inputs."""
import hashlib, json, sys
from pathlib import Path
import numpy as np
import onnx
from onnx import helper as h, numpy_helper as nh

original, dest = map(Path, sys.argv[1:])
assert hashlib.sha256(original.read_bytes()).hexdigest() == "65c57ba21957e6e364baca1f94ead350cd341aa45f00a51f827305c3eb260d2b"
dest.mkdir()
model = onnx.load(original,load_external_data=False)
onnx.checker.check_model(model)
g = model.graph
n = list(g.node)
w = {v.name:v for v in g.initializer}
assert len(n)==926 and len(w)==214 and len(g.input)==1
assert all(not v.external_data for v in w.values())
assert list(n[0].input)[0]=="pixel_values" and n[0].op_type=="Conv"
k, b = [nh.to_array(w[name]).astype(np.float64) for name in n[0].input[1:]]
assert k.shape==(192,3,16,16)
assert all(all(v==0 for v in a.ints) for a in n[0].attribute if a.name=="pads")
mu, sd = np.array([.485,.456,.406]), np.array([.229,.224,.225])
alpha = sd[1]/sd
delta = (mu[1]-mu)/sd
fold = (k*alpha[None,:,None,None]).sum(axis=1,keepdims=True)
shift = b+(k*delta[None,:,None,None]).sum(axis=(1,2,3))
# Bound coefficient conversion alone on |gray|<=3, not accumulated float dot error.
def narrow(x):
    assert np.isfinite(x).all()
    return x.astype("<f4")
rounding = (3*np.abs(fold-narrow(fold)).sum(axis=(1,2,3))+np.abs(shift-narrow(shift))).max()
for name,val in zip(n[0].input[1:],(fold,shift)):
    w[name].CopyFrom(nh.from_array(narrow(val),name))
g.input[0].type.tensor_type.shape.dim[1].dim_value=1

# Last-layer attention: keys and values remain complete. Query and
# residual use the exact token order and indices of the two public heads.
assert n[908].op_type=="Slice" and n[908].input[0]==n[903].output[0]
assert [nh.to_array(n[i].attribute[0].t).tolist() for i in range(904,908)]==[[1],[-100],[2**63-1],[1]]
assert n[860].input[0]==n[831].output[0] and n[888].input[1]==n[830].output[0]
def last(x,name):
    return h.make_node("Slice",[x,*n[908].input[1:]],[name],name=name)
cuts = [last(n[831].output[0],"P8_query"),last(n[830].output[0],"P8_skip")]
n[860].input[0]="P8_query"
n[888].input[1]="P8_skip"
# Materialize the two disjoint parameter sets on the normalized row port.
heads={}
seen=set()
for i in (909,917):
    assert n[i].input[0]==n[908].output[0]
    for j in [i,i+3,i+6]:
        assert n[j].op_type=="MatMul" and n[j+1].op_type=="Add"
        assert n[j].output[0]==n[j+1].input[1]
        if j!=i+6:
            assert n[j+2].op_type=="Relu" and n[j+2].output[0]==n[j+3].input[0]
        for letter,key in (("w",n[j].input[1]),("b",n[j+1].input[0])):
            assert key not in seen
            seen.add(key)
            heads[letter+str(j)]=nh.to_array(w[key])
assert n[925].op_type=="Sigmoid" and [n[916].output[0],n[925].output[0]]==["logits","pred_boxes"]
new=n[:860]+n[904:908]+cuts+n[860:904]
assert set(w)-{s for node in new for s in node.input}==seen
del g.node[:]
g.node.extend(new)
del g.output[:]
g.output.append(h.make_tensor_value_info(n[903].output[0],onnx.TensorProto.FLOAT,[1,100,192]))
for v in list(g.initializer):
    if v.name in seen:g.initializer.remove(v)
onnx.checker.check_model(model,full_check=True)
onnx.save(model,dest/"trunk.onnx")
np.savez(dest/"heads.npz",**heads)
files={f.name:[f.stat().st_size,hashlib.sha256(f.read_bytes()).hexdigest()] for f in dest.iterdir()}
print(json.dumps(dict(nodes=len(g.node),heads={k:[list(x.shape),int(np.count_nonzero(x))] for k,x in heads.items()},
                      files=files,cast_bound=float(rounding))))
