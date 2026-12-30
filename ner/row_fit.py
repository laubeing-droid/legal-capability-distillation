"""S1 repair attempt. Freeze every learned row, contextual layer, and classifier."""
from pathlib import Path
import random
import time
import sys
import resource
import numpy as np
import torch
from teacher import load,sha,require,save
from s1 import S1,pack,quick,silver,silver_loss
import gold
from codec import Codec

HERE=Path(__file__).resolve().parent


def train(root,data,extra,out):
    out.mkdir(mode=0o700)
    start=time.perf_counter()
    cpu=time.process_time()
    torch.set_num_threads(2)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.manual_seed(77202)
    rng=random.Random(77202)
    src=HERE/'results/tune'
    require(sha(src/'weights.npz')==load(src/'manifest.json')['weights_sha256'],'parent')
    model=S1()
    with np.load(src/'weights.npz',allow_pickle=False) as a:
        model.load_state_dict({k:torch.from_numpy(v) for k,v in a.items()})
    codec=Codec(root/'vocab.txt')
    val=list(gold.project(codec,gold.DEV))
    soft=silver(extra,'rows')
    dev=silver(data,'dev')
    model.requires_grad_(False)
    emb=model.emb.weight.requires_grad_(True)
    old=emb.detach().clone()
    allowed=torch.zeros(21128,dtype=torch.bool)
    for ids,z in soft:
        allowed[ids]=True
    allowed&=~old.any(dim=1)
    allowed[:104]=False
    epochs=12
    opt=torch.optim.Adam([emb],lr=.045)
    schedule=torch.optim.lr_scheduler.CosineAnnealingLR(opt,epochs*((len(soft)+63)//64),eta_min=.002)
    curve=[]
    for epoch in range(epochs):
        order=list(range(len(soft)))
        rng.shuffle(order)
        losses=[]
        for k in range(0,len(order),64):
            args,t,_,mask=pack([soft[j] for j in order[k:k+64]])
            opt.zero_grad(set_to_none=True)
            z=model(*args)
            loss=silver_loss(z,t,mask,0.)
            require(bool(torch.isfinite(loss)),'nonfinite')
            loss.backward()
            emb.grad[~allowed]=0
            opt.step()
            schedule.step()
            losses.append(float(loss.detach()))
        curve.append(dict(epoch=epoch+1,loss=float(np.mean(losses)),dev=quick(model,dev),gold_dev=quick(model,val)))
    file=out/'parameters.npz'
    require(torch.equal(emb[~allowed],old[~allowed]),'frozen row changed')
    changed=int((emb!=old).any(1).sum())
    np.savez(file,**{k:v.detach().numpy() for k,v in model.state_dict().items()})
    save(out/'train.json',dict(arm='rows',parent=sha(src/'weights.npz'),epochs=epochs,examples=len(soft),
            init_seed=77202,seen_ids=int(emb.any(dim=1).sum()),gold_rows=0,changed_rows=changed,
            trained_params=changed*32,parameters_sha256=sha(file),torch=torch.__version__,source=sha(__file__),
            log=curve,wall_s=time.perf_counter()-start,cpu_s=time.process_time()-cpu,
            rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    print(changed,curve[-1])


if __name__=='__main__':
    train(*map(Path,sys.argv[1:]))
