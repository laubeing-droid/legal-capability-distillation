"""Post-fit contract checks, without an optimizer or any access to holdout data."""
import random
import sys
from pathlib import Path
import numpy as np
import torch
from torch.nn import functional as F
import gold
from codec import Codec
from s1 import S1,pack,silver,endpoints,silver_loss
from teacher import load,require,save,sha,run,session,feeds
from export import formula


def entropy_stats(soft):
    entropy=[]
    docs=[]
    weights=[]
    for ids,z in soft:
        z=z[1:-1].astype(np.float64)
        lp=z-np.logaddexp.reduce(z,axis=1,keepdims=True)
        h=-(np.exp(lp)*lp).sum(1)/np.log(7)
        w=1+np.minimum((h-.20)/.10,(.85-h)/.20).clip(0,1)
        entropy.extend(h)
        docs.append(w.mean())
        weights.append(w)
    def neff(w):
        return float(np.sum(w)**2/np.square(w).sum())
    h=np.array(entropy)
    w=np.concatenate(weights)
    return dict(token_count=len(w),max_weight=float(w.max()),token_neff=neff(w),
                doc_count=len(docs),doc_mean_neff=neff(docs),
                mid=int(((h>=.25)&(h<=.7)).sum()),above_092=int((h>.92).sum()))


def contributions(z,t,m):
    p=t.softmax(-1)
    cls=p.argmax(-1)
    inside=(cls!=0)&m
    begin=(cls%2==1)&m
    end=inside&~F.pad((inside&~begin)[:,1:],(0,1))
    h=-(p*t.log_softmax(-1)).sum(-1)/np.log(7)
    w=(.5+.5*inside+(begin|end).float())*m*(1+torch.minimum((h-.2)/.1,(.85-h)/.2).clamp(0,1))
    kl=4*F.kl_div((z/2).log_softmax(-1),(t/2).softmax(-1),reduction='none').sum(-1)
    dz=z-t
    l2=.25*(dz-dz.mean(-1,keepdim=True)).square().sum(-1)
    bce=.3*F.binary_cross_entropy(endpoints(z.softmax(-1),m),endpoints(p,m),reduction='none').mean(-1)
    parts=[(v*w).sum()/w.sum() for v in (kl,l2,bce)]
    total=silver_loss(z,t,m,1.)
    require(torch.allclose(sum(parts),total,atol=1e-6),'loss decomposition')
    mid=(h>=.25)&(h<=.7)&m
    subset=(mid*(kl+l2+bce)*w).sum()/w.sum()
    return [float(v.detach()) for v in parts],total,subset,int(mid.sum())


def gradient(model,soft,hard):
    args,t,tags,mask=pack(soft+hard)
    z=model(*args)
    n=len(soft)
    parts,loss,mid,count=contributions(z[:n],t[:n],mask[:n])
    ce=2*F.cross_entropy(z.flatten(0,1),tags.flatten())
    def norm(v):
        gs=torch.autograd.grad(v,(model.out.weight,model.out.bias),retain_graph=True)
        return float(torch.cat([g.flatten() for g in gs]).norm())
    return dict(mid_count=count,weighted_kl_mse_bce=parts,weighted_gold=float(ce.detach()),
                all_silver_norm=norm(loss),mid_silver_norm=norm(mid),gold_norm=norm(ce))


def check(root,data,params,out):
    torch.set_num_threads(1)
    codec=Codec(root/'vocab.txt')
    hard=list(gold.project(codec,gold.TRAIN))
    cal=list(gold.project(codec,gold.CAL))
    soft=silver(data,'silver')
    stats=entropy_stats(soft)
    model=S1()
    meta=load(params/'manifest.json')
    require(sha(params/'weights.npz')==meta['weights_sha256'],'model hash')
    with np.load(params/'weights.npz',allow_pickle=False) as a:
        w=dict(a)
    model.load_state_dict({k:torch.from_numpy(v) for k,v in w.items()})
    model.eval()
    f=feeds([x for x,y in cal])
    with torch.inference_mode():
        v=model(**{k:torch.from_numpy(x) for k,x in f.items()}).numpy()
    delta=float(abs(formula(w,f)-v).max())
    require(delta<1e-4,'PyTorch / NumPy mismatch')
    # Recreate the sequence of minibatches but evaluate the gradients only
    # at the frozen FINAL weights on 8 disjoint batches from the final epoch.
    rng=random.Random(30171)
    metrics=[]
    for epoch in range(24):
        order=list(range(len(soft)))
        rng.shuffle(order)
        for j in range(64):
            batch=rng.sample(hard,8)
            if epoch==23 and j%8==0:
                metrics.append(gradient(model,[soft[i] for i in order[64*j:64*(j+1)]],batch))
    result=dict(arm='mix',torch_numpy_max_err=delta,weights=meta['weights_sha256'],
                entropy=stats,gradient_snapshots=metrics,mid_gt_gold=sum(x['mid_silver_norm']>x['gold_norm'] for x in metrics))
    save(out,result)
    print(stats,delta,result['mid_gt_gold'])


if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
