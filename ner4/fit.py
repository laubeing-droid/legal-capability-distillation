"""All student optimizations use only the archived tune coefficients and new teacher responses."""
import os,sys,hashlib,random,resource,time
from pathlib import Path
import numpy as np
import torch
from torch import nn
from torch.nn import functional as F
from s1 import S1,pack,silver_loss
from teacher import verify,load,sha,save,require,SHA,MODEL
from material import queries

HERE=Path(__file__).resolve().parent
OLD=HERE.parent/'ner/results'
PARENT=OLD/'tune'
ARMS={'natural':(32,3,'rows'),'free':(32,3,'free'),'lex':(32,3,'lex'),
      'shuffled':(32,3,'shuffled'),'long':(32,4,'lex'),'wide':(64,4,'lex')}


def training(data,chunks):
    result=[]
    texts=list(queries())
    pins=[]
    for j in range(chunks):
        meta=load(data/(str(j)+'.json'))
        p=data/(str(j)+'.npz')
        require(sha(p)==meta['sha256'] and meta['teacher']==SHA and
                meta['source']==sha(HERE/'material.py'),'batch provenance')
        block=texts[1024*j:1024*(j+1)]
        require(meta['queries']==hashlib.sha256(b'\0'.join(x.encode() for f,h,x in block)).hexdigest(),'queries')
        with np.load(p,allow_pickle=False) as r:
            cuts=r['sizes'].cumsum()[:-1]
            result.extend(zip(np.split(r['ids'],cuts),np.split(r['scores'],cuts),strict=True))
        pins.append(meta['sha256'])
    return result,pins


def teacher_rows(root,shuffle):
    import onnx
    from onnx import numpy_helper
    verify(root)
    g=onnx.load(str(root/MODEL),load_external_data=False).graph
    key='bert.embeddings.word_embeddings.weight'
    emb=numpy_helper.to_array(next(x for x in g.initializer if x.name==key))
    require(emb.shape==(21128,768) and hashlib.sha256(emb.tobytes()).hexdigest()==
            load(OLD/'probe.json')['weights'][key]['sha256'],'teacher rows')
    x=torch.from_numpy(emb.copy())
    x=F.layer_norm(x,(768,),eps=1e-5)
    if shuffle:
        x=x[torch.randperm(len(x),generator=torch.Generator().manual_seed(42021))]
    x[:104]=0
    return x


class Increment(S1):
    def __init__(self,root,name):
        super().__init__()
        width,layers,style=ARMS[name]
        require(sha(PARENT/'weights.npz')==load(PARENT/'manifest.json')['weights_sha256'],'parent lock')
        with np.load(PARENT/'weights.npz',allow_pickle=False) as z:
            self.load_state_dict({k:torch.from_numpy(v) for k,v in z.items()})
        self.style=style
        if layers==4:
            self.depth.append(nn.Conv1d(64,64,3,groups=64,padding=8,dilation=8))
            self.point.append(nn.Linear(64,64))
            # Tiny positive starting response so the ReLU can train.
            nn.init.zeros_(self.point[-1].weight)
            nn.init.constant_(self.point[-1].bias,1e-5)
        if width==64:
            new=nn.Linear(64,64)
            with torch.no_grad():
                new.weight[:,:32].copy_(self.proj.weight)
                new.bias.copy_(self.proj.bias)
            self.proj=new
            self.emb=nn.Embedding.from_pretrained(F.pad(self.emb.weight.detach(),(0,32)),freeze=False,padding_idx=0)
        if style in ('lex','shuffled'):
            self.features=teacher_rows(root,style=='shuffled')
            self.A=nn.Parameter(torch.zeros(768,width))
        self.original=self.emb.weight.detach().clone()

    def forward(self,input_ids,attention_mask,token_type_ids):
        m=(attention_mask*(1-token_type_ids)).unsqueeze(-1).float()
        e=self.emb(input_ids)
        if hasattr(self,'A'):
            e=e+self.features[input_ids]@self.A
        x=self.proj(e)*m
        for depth,point in zip(self.depth,self.point):
            x=(x+F.relu(point(depth(x.transpose(1,2)).transpose(1,2))))*m
        return self.out(F.relu(self.h2(F.relu(self.h1(x)))))*m

    @torch.no_grad()
    def freeze(self,path):
        w={k:v.numpy() for k,v in self.state_dict().items() if k!='A'}
        if hasattr(self,'A'):
            w['emb.weight']=(self.emb.weight+self.features@self.A).numpy()
            np.savez_compressed(path.with_suffix('.adapter.npz'),A=self.A.numpy(),
                              update=(self.emb.weight-self.original).numpy())
        np.savez_compressed(path,**w)
        return int(w['emb.weight'].any(1).sum())


def cap(rows,budget):
    result=[]
    for ids,z in rows:
        n=len(ids)-2
        if budget>=n:
            result.append((ids,z))
        elif budget>0:
            # Keep the entire sequence including true suffix as context. Mask excess loss positions.
            result.append((ids,z))
        budget-=n
        if budget<=0:
            return result, -budget
    raise ValueError('not enough tokens')


def fit(root,data,out,name,chunks):
    out.mkdir(mode=0o700)
    start,cpu=time.perf_counter(),time.process_time()
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    seed=77202 if name=='natural' else 42019
    torch.manual_seed(seed)
    rng=random.Random(seed)
    rows,pins=training(data,chunks)
    model=Increment(root,name)
    sparse=name=='natural'
    epochs=12 if sparse else 8
    excess=0
    if sparse:
        rows,excess=cap(rows,59223)
        model.requires_grad_(False)
        model.emb.weight.requires_grad_(True)
        allowed=~model.original.any(1)
        allowed[:104]=False
        opt=torch.optim.Adam([model.emb.weight],lr=.045)
        batches=45
    else:
        main=[p for k,p in model.named_parameters() if k not in ('emb.weight','A')]
        groups=[dict(params=main,lr=.0018),dict(params=[model.emb.weight],lr=.009,weight_decay=0.)]
        if hasattr(model,'A'):
            groups.append(dict(params=[model.A],lr=.0008))
        opt=torch.optim.AdamW(groups,weight_decay=.001)
        batches=(len(rows)+63)//64
    schedule=torch.optim.lr_scheduler.CosineAnnealingLR(opt,epochs*batches,eta_min=.002 if sparse else .0001)
    curve=[]
    N=sum(len(x)-2 for x,y in rows)-excess
    for epoch in range(epochs):
        order=list(range(len(rows)))
        rng.shuffle(order)
        losses=[]
        active=0
        for j in range(batches):
            indices=order[j*len(order)//batches:(j+1)*len(order)//batches]
            args,t,_,m=pack([rows[i] for i in indices])
            if excess and len(rows)-1 in indices:
                u=indices.index(len(rows)-1)
                m[u,len(rows[-1][0])-1-excess:]=False
            active+=int(m.sum())
            opt.zero_grad(set_to_none=True)
            if not sparse:
                args[0][m&(torch.rand(m.shape)<.05)]=0
            z=model(*args)
            loss=silver_loss(z,t,m,0.)
            require(bool(torch.isfinite(loss)),'nonfinite')
            loss.backward()
            if sparse:
                model.emb.weight.grad[~allowed]=0
            else:
                torch.nn.utils.clip_grad_norm_(model.parameters(),3.)
            opt.step()
            schedule.step()
            losses.append(float(loss.detach()))
        require(active==N,'token count')
        r=dict(epoch=epoch+1,loss=float(np.mean(losses)),tokens=active)
        if epoch+1 in (2,5,epochs):
            p=out/(str(epoch+1)+'.npz')
            r['nonzero']=model.freeze(p)
            r['sha256']=sha(p)
            if hasattr(model,'A'):
                r['adapter']=sha(p.with_suffix('.adapter.npz'))
            print(name,epoch+1,round(r['loss'],5),r['nonzero'],round(time.perf_counter()-start,2),flush=True)
        curve.append(r)
    if sparse:
        require(torch.equal(model.emb.weight[~allowed],model.original[~allowed]),'old rows changed')
    save(out/'train.json',dict(arm=name,seed=seed,model=ARMS[name],source=sha(__file__),
        init=sha(PARENT/'weights.npz'),teacher=SHA,chunks=pins,records=len(rows),epochs=epochs,
        masked_tail=excess,steps=batches*epochs,log=curve,torch=torch.__version__,
        wall_s=time.perf_counter()-start,cpu_s=time.process_time()-cpu,
        rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))


if __name__=='__main__':
    os.umask(0o077)
    fit(*map(Path,sys.argv[1:4]),sys.argv[4],int(sys.argv[5]))
