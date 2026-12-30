"""Continue the frozen mask S1 on new unlabeled contexts using actual teacher logits."""
from pathlib import Path
import random
import sys
import time
import resource
import numpy as np
import torch
from torch.nn import functional as F
from teacher import require,sha,load,save
from s1 import S1,pack,silver,silver_loss,quick
from codec import Codec
import gold

HERE=Path(__file__).resolve().parent


def refine(root,data,extra,out):
    out.mkdir(mode=0o700)
    start=time.perf_counter()
    cpu=time.process_time()
    torch.set_num_threads(2)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.manual_seed(82022)
    rng=random.Random(82022)
    src=HERE/'results/mask'
    require(sha(src/'weights.npz')==load(src/'manifest.json')['weights_sha256'],'parent')
    model=S1()
    with np.load(src/'weights.npz',allow_pickle=False) as a:
        model.load_state_dict({k:torch.from_numpy(v) for k,v in a.items()})
    codec=Codec(root/'vocab.txt')
    hard=list(gold.project(codec,gold.TRAIN))
    val=list(gold.project(codec,gold.DEV))
    soft=silver(extra,'context')
    dev=silver(data,'dev')
    require(len(soft)==2048,'query size')
    opt=torch.optim.AdamW(model.parameters(),lr=.0025,weight_decay=.001)
    epochs=10
    decay=torch.optim.lr_scheduler.CosineAnnealingLR(opt,epochs*32,eta_min=.0002)
    curve=[]
    for epoch in range(epochs):
        order=list(range(len(soft)))
        rng.shuffle(order)
        losses=[]
        for k in range(0,len(order),64):
            batch=[soft[j] for j in order[k:k+64]]+rng.sample(hard,8)
            args,t,tags,m=pack(batch)
            args[0][m&(torch.rand(m.shape)<.12)]=0
            opt.zero_grad(set_to_none=True)
            z=model(*args)
            # Remove entropy boost in response to the first audit. Gold stays exclusive.
            loss=silver_loss(z[:64],t[:64],m[:64],0.)+2*F.cross_entropy(z.flatten(0,1),tags.flatten())
            require(bool(torch.isfinite(loss)),'nonfinite')
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(),3.)
            opt.step()
            decay.step()
            losses.append(float(loss.detach()))
        curve.append(dict(epoch=epoch+1,loss=float(np.mean(losses)),dev=quick(model,dev),gold_dev=quick(model,val)))
    file=out/'parameters.npz'
    np.savez(file,**{k:v.detach().numpy() for k,v in model.state_dict().items()})
    save(out/'train.json',dict(arm='tune',parent=sha(src/'weights.npz'),epochs=epochs,examples=len(soft),
            init_seed=82022,seen_ids=int(model.emb.weight.any(dim=1).sum()),gold_rows=len(hard),
            trained_params=sum(p.numel() for p in model.parameters()),parameters_sha256=sha(file),
            torch=torch.__version__,source=sha(__file__),log=curve,gold=sha(gold.__file__),
            wall_s=time.perf_counter()-start,cpu_s=time.process_time()-cpu,
            rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    print(curve[-1])


if __name__=='__main__':
    refine(*map(Path,sys.argv[1:]))
