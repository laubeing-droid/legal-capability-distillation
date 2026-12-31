"""Read one compiled circuit or the public source, never both. No truth access."""
from pathlib import Path
import hashlib, json, sys, time
import numpy as np
from PIL import Image
import onnxruntime as ort

mode, model, folder, out = sys.argv[1:]
assert mode in {"circuit","original"}
fast = mode=="circuit"
model = Path(model)
opt=ort.SessionOptions()
opt.intra_op_num_threads=opt.inter_op_num_threads=1
if fast:
    files=json.loads((model/"build.json").read_text())["files"]
    assert set(files)=={"trunk.onnx","heads.npz"}
    for k,(_,sha) in files.items():
        assert hashlib.sha256((model/k).read_bytes()).hexdigest()==sha
    heads=dict(np.load(model/"heads.npz",allow_pickle=False))
    model=model/"trunk.onnx"
else:
    assert hashlib.sha256(model.read_bytes()).hexdigest()=="65c57ba21957e6e364baca1f94ead350cd341aa45f00a51f827305c3eb260d2b"
net=ort.InferenceSession(str(model),sess_options=opt,providers=["CPUExecutionProvider"])

def readout(x, i, meter):
    for j in (i,i+3,i+6):
        w=heads["w"+str(j)]
        if j==i:
            y=x@w
        else:
            # Grouped execution: only erase a column when it is zero on every query.
            nnz=np.count_nonzero(w,axis=1)
            active=x>0
            ids=np.flatnonzero(np.any(active,axis=0))
            meter[j]=[int(active.sum()),int(active.sum(axis=0)@nnz),len(ids),100*len(ids)*w.shape[1]]
            y=x[:,ids]@w[ids,:]
        x=y+heads["b"+str(j)]
        if j!=i+6:x=np.maximum(x,0)
    return x if i==909 else 1/(1+np.exp(-x))

rows=[]
results=[]
for path in sorted(Path(folder).glob("*.png")):
    start=time.perf_counter_ns()
    im=Image.open(path)
    if im.mode!="L" or im.size!=(640,640):raise ValueError("only grayscale pages of the declared size")
    grey=np.asarray(im,dtype=np.float64)/255.
    meter={}
    if fast:
        a=((grey-.456)/.224).astype(np.float32)[None,None]
    else:
        a=np.ascontiguousarray(((grey[None]-np.array([.485,.456,.406])[:,None,None])/
             np.array([.229,.224,.225])[:,None,None])[None],dtype=np.float32)
    ready=time.perf_counter_ns()
    ports=net.run(None,{"pixel_values":a})
    if fast:
        (z,)=ports
        assert z.shape==(1,100,192)
        cls,boxes=readout(z[0],909,meter),readout(z[0],917,meter)
    else:
        cls,boxes=ports[0][0],ports[1][0]
    end=time.perf_counter_ns()
    r=np.concatenate((cls,boxes),axis=1)
    assert r.shape==(100,6) and np.isfinite(r).all()
    results.append(r)
    rows.append(dict(page=path.name,prep=ready-start,forward=end-ready,active=meter))
assert len(results)==24
np.save(out,np.stack(results),allow_pickle=False)
print(json.dumps(dict(lane=mode,pages=rows,ort=ort.__version__,provider=net.get_providers(),
                      ports=hashlib.sha256(np.stack(results).tobytes()).hexdigest())))
