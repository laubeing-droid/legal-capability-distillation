"""S1 only. All affine coefficients and embedding rows exported explicitly."""
from pathlib import Path
import random
import resource
import sys
import time
import torch
import torch.nn.functional as F
from torch import nn
import numpy as np
from teacher import save,load,sha,require,SHA
from codec import Codec
import gold


class S1(nn.Module):
    def __init__(self):
        super().__init__()
        self.emb=nn.Embedding(21128,32,padding_idx=0)
        self.proj=nn.Linear(32,64)
        self.depth=nn.ModuleList([nn.Conv1d(64,64,3,groups=64,padding=d,dilation=d) for d in [1,2,4]])
        self.point=nn.ModuleList([nn.Linear(64,64) for _ in range(3)])
        self.h1=nn.Linear(64,64)
        self.h2=nn.Linear(64,32)
        self.out=nn.Linear(32,7)

    def forward(self,input_ids,attention_mask,token_type_ids):
        # LCA single-sequence contract. Token types are zero.
        mask=(attention_mask*(1-token_type_ids)).unsqueeze(-1).float()
        x=self.proj(self.emb(input_ids))*mask
        for depth,point in zip(self.depth,self.point):
            filtered=depth(x.transpose(1,2)).transpose(1,2)
            x=(x+F.relu(point(filtered)))*mask
        return self.out(F.relu(self.h2(F.relu(self.h1(x)))))*mask


def silver(data,split):
    p=data/(split+'.npz')
    meta=load(data/'measure.json')
    require(meta['teacher']==SHA and meta['data'][split]['sha256']==sha(p),'silver integrity')
    with np.load(p,allow_pickle=False) as a:
        cuts=a['sizes'].cumsum()[:-1]
        return list(zip(np.split(a['ids'],cuts),np.split(a['scores'],cuts),strict=True))


def pack(rows):
    n=max(len(a) for a,y in rows)
    ids=torch.zeros(len(rows),n,dtype=torch.long)
    y=torch.zeros(len(rows),n,7)
    tags=torch.full_like(ids,-100)
    for i,(a,z) in enumerate(rows):
        ids[i,:len(a)]=torch.from_numpy(a)
        target=y if z.ndim==2 else tags
        target[i,1:len(a)-1]=torch.from_numpy(z[1:-1])
    m=ids.ne(0)
    return (ids,m.long(),torch.zeros_like(ids)),y,tags,m & ids.ne(101) & ids.ne(102)


def endpoints(p,mask):
    start=p[:,:,[1,3,5]].sum(-1)
    nxt=(p[:,:,[2,4,6]].sum(-1)*mask)[:,1:]
    end=(1-p[:,:,0])*(1-F.pad(nxt,(0,1)))
    return torch.stack([start,end],dim=-1).clamp(1e-6,1-1e-6)


def silver_loss(z,t,mask,ramp):
    p=t.softmax(-1)
    cls=p.argmax(-1)
    inside=(cls!=0) & mask
    begin=(cls%2==1) & mask
    end=inside & ~F.pad((inside & ~begin)[:,1:],(0,1))
    pos=.5+.5*inside+(begin|end).float()
    entropy=-(p*t.log_softmax(-1)).sum(-1)/np.log(7)
    band=torch.minimum((entropy-.20)/.10,(.85-entropy)/.20).clamp(0,1)
    ent=1+ramp*band
    eff=((ent*mask).sum()**2)/(((ent**2)*mask).sum()*mask.sum())
    if eff<.65:
        ent=torch.ones_like(ent)
    w=pos*ent*mask
    kl=4*F.kl_div((z/2).log_softmax(-1),(t/2).softmax(-1),reduction='none').sum(-1)
    diff=z-t
    mse=(diff-diff.mean(-1,keepdim=True)).square().sum(-1)
    bce=F.binary_cross_entropy(endpoints(z.softmax(-1),mask),endpoints(p,mask),reduction='none').mean(-1)
    return ((kl+.25*mse+.3*bce)*w).sum()/w.sum()


def quick(model,rows):
    args,t,tags,mask=pack(rows)
    with torch.inference_mode():
        z=model(*args)[mask]
        if rows[0][1].ndim==1:
            correct=z.argmax(-1)==tags[mask]
            return dict(ce=float(F.cross_entropy(z,tags[mask])),agreement=float(correct.float().mean()))
        p=t[mask].softmax(-1)
        return dict(kl=float(F.kl_div(z.log_softmax(-1),p,reduction='batchmean')),
                    agreement=float((z.argmax(-1)==p.argmax(-1)).float().mean()))


def train(root,data,out,mode,n,epochs):
    require(mode in ['silver','gold','mix','flat','mask','matched'],'mode')
    require(n>=64 and epochs>=1,'training budget')
    out.mkdir(mode=0o700)
    tic=time.perf_counter()
    c0=time.process_time()
    torch.set_num_threads(2)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.manual_seed(30171)
    rng=random.Random(30171)
    codec=Codec(root/'vocab.txt')
    hard=list(gold.project(codec,gold.TRAIN))
    val=list(gold.project(codec,gold.DEV))
    soft=silver(data,'silver')[:n] if mode!='gold' else []
    if mode=='matched':
        # Identical random draws, vocabulary support, padding, gold batches and LR as mix.
        # Drop every teacher target before optimization; gradients come only from gold.
        soft=[(ids,np.zeros_like(z)) for ids,z in soft]
    dev=silver(data,'dev')
    model=S1()
    seen=torch.zeros(21128,dtype=torch.bool)
    for ids,_ in soft+([] if mode=='silver' else hard):
        seen[ids]=True
    with torch.no_grad():
        model.emb.weight[~seen]=0
    opt=torch.optim.AdamW(model.parameters(),lr=.006,weight_decay=.001)
    batches=max(1,(len(soft)+63)//64)
    if mode=='gold':
        batches=4
    plan=torch.optim.lr_scheduler.CosineAnnealingLR(opt,epochs*batches,eta_min=.0005)
    log=[]
    for e in range(epochs):
        model.train()
        order=list(range(len(soft)))
        rng.shuffle(order)
        ramp=min(1,max(0,4*e/epochs-1)) if mode!='flat' else 0
        losses=[]
        for j in range(batches):
            batch=[soft[k] for k in order[64*j:64*(j+1)]]
            if mode!='silver':
                batch+=rng.sample(hard,15 if mode=='gold' else 8)
            args,t,tags,mask=pack(batch)
            opt.zero_grad(set_to_none=True)
            if mode=='mask':
                # Only during training. Zero is the embedding of an unseen ID, not an attention gap.
                args[0][mask & (torch.rand(mask.shape)<.12)]=0
            z=model(*args)
            loss=0.
            if mode not in ('gold','matched'):
                count=min(64,len(soft)-j*64)
                loss=silver_loss(z[:count],t[:count],mask[:count],ramp)
            if mode!='silver':
                loss=loss+2*F.cross_entropy(z.flatten(0,1),tags.flatten())
            require(bool(torch.isfinite(loss)),'nonfinite loss')
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(),3.)
            opt.step()
            plan.step()
            losses.append(float(loss.detach()))
        model.eval()
        log.append(dict(epoch=e+1,loss=float(np.mean(losses)),dev=quick(model,dev),gold_dev=quick(model,val)))
        if e in [0,epochs-1] or (e+1)%5==0:
            print(mode,log[-1],round(time.perf_counter()-tic,2),flush=True)
    dest=out/'parameters.npz'
    np.savez(dest,**{k:v.detach().numpy() for k,v in model.state_dict().items()})
    save(out/'train.json',dict(arm=mode,epochs=epochs,examples=len(soft),gold_rows=0 if mode=='silver' else len(hard),
         soft_targets=0 if mode=='matched' else len(soft),init_seed=30171,seen_ids=int(seen.sum()),trained_params=sum(p.numel() for p in model.parameters()),
         parameters_sha256=sha(dest),log=log,torch=torch.__version__,source=sha(__file__),gold=sha(gold.__file__),
         wall_s=time.perf_counter()-tic,cpu_s=time.process_time()-c0,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))


if __name__=='__main__':
    train(*map(Path,sys.argv[1:4]),sys.argv[4],*map(int,sys.argv[5:]))
