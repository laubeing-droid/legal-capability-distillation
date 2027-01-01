"""Compile a *language*, never its answers. Only the current request and past returns enter this process."""
from pathlib import Path
import json, sys, time, hashlib, resource
import torch
from torch import nn
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from network import load, send, digest

CONF=json.loads((HERE/"conditional.json").read_bytes())

def trie(tok,names,limit):
    # Exhaustive grammar of the two genuine read-only ports. Never derived from task key.
    alphabet={}
    for tool in names:
        for i in range(1,limit+1):
            body=json.dumps(dict(name=tool,arguments=dict(article=i)),ensure_ascii=False)
            alphabet["<tool_call>\n"+body+"\n</tool_call>"]=json.loads(body)
    alphabet["收到"]=None
    root={}
    for text,ids in zip(alphabet,tok(list(alphabet),add_special_tokens=False)["input_ids"],strict=True):
        ptr=root
        for idx in ids:
            if -1 in ptr: raise ValueError("prefix")
            ptr=ptr.setdefault(idx,{})
        if ptr: raise ValueError("collision")
        ptr[-1]=alphabet[text]
    return root

def branch_rows(t):
    if -1 in t:return set()
    s=set(t) if len(t)>1 else set()
    for child in t.values():s.update(branch_rows(child))
    return s

@torch.no_grad()
def thin_layers(net,folder):
    rows=[]
    for j,layer in enumerate(net.model.layers):
        mlp=layer.mlp
        g,u,d=[o.weight for o in (mlp.gate_proj,mlp.up_proj,mlp.down_proj)]
        impact=g.float().abs().sum(1)*u.float().abs().sum(1)*d.float().abs().amax(0)
        assert torch.isfinite(impact).all()
        k=g.shape[0]//4
        rank=torch.argsort(impact,stable=True)
        keep=rank[k:].sort().values
        for p,dim in ((mlp.gate_proj,0),(mlp.up_proj,0),(mlp.down_proj,1)):
            assert p.bias is None
            p.weight=nn.Parameter(p.weight.index_select(dim,keep),requires_grad=False)
            p.out_features,p.in_features=p.weight.shape
        mlp.intermediate_size=len(keep)
        # Smallest dropped-channel envelope under a common uniform input radius,
        # for this additive infinity-bound only. All runtime arithmetic is finite precision.
        row=dict(layer=j,removed=k,kept=len(keep),kept_sha=digest(keep.numpy()),
                 fp32_lost_radius_factor=float(impact[rank[:k]].double().sum()))
        path=folder/("keep%02d.json"%j)
        path.write_text(json.dumps(keep.tolist()))
        rows.append(row)
    return rows

class Engine:
    def __init__(self,model,tok,spec,mode,folder):
        self.mode=mode
        self.core=model.model
        self.full=model.lm_head
        self.tok=tok
        self.spec=spec
        self.tree=trie(tok,[x["function"]["name"] for x in spec],CONF["articles"])
        keys=sorted(branch_rows(self.tree))
        self.rows={token:i for i,token in enumerate(keys)}
        self.sliced=None
        if mode!="dense":
            self.sliced=self.full.weight.detach().index_select(0,torch.tensor(keys))
        self.info=dict(readout_ids=keys,head_rows=len(keys) if self.sliced is not None else self.full.weight.shape[0],
                       original_params=sum(p.numel() for p in model.parameters()))
        if mode=="thin":
            self.info["filter"]=thin_layers(model,folder)
        self.info["base_params"]=sum(p.numel() for p in model.parameters())
        self.info["extra_head"]=0 if self.sliced is None else self.sliced.numel()
        self.prefix=[]
        self.cache=None

    @torch.inference_mode()
    def step(self,data):
        start=time.perf_counter_ns()
        cpu=time.process_time_ns()
        if data["reset"]:
            self.cache=None
            self.prefix=[]
        message=self.tok.apply_chat_template(data["history"],tools=self.spec,tokenize=False,enable_thinking=False,add_generation_prompt=True)
        tokens=self.tok.encode(message,add_special_tokens=False)
        k=0
        for a,b in zip(tokens[:-1],self.prefix):
            if a!=b:break
            k+=1
        discard=len(self.prefix)-k
        if k==0: self.cache=None
        elif discard:self.cache.crop(k)
        self.prefix=tokens[:k]
        pending=tokens[k:]
        t=self.tree
        log=[]
        path=[]
        while -1 not in t:
            keys=sorted(t)
            if len(keys)==1:
                chosen=keys[0]
            else:
                assert pending and len(pending)+len(self.prefix)<=8192
                ids=torch.tensor([pending],dtype=torch.long)
                result=self.core(input_ids=ids,past_key_values=self.cache,use_cache=True)
                hidden=result.last_hidden_state[0,-1]
                self.cache=result.past_key_values
                assert self.cache.get_seq_length()==len(self.prefix)+len(pending)
                if self.sliced is None:
                    scores=self.full(hidden)[keys]
                else:
                    scores=nn.functional.linear(hidden,self.sliced)[[self.rows[i] for i in keys]]
                assert torch.isfinite(scores).all()
                winner=scores.argmax().item()
                chosen=keys[winner]
                vals=scores.float().tolist()
                log.append(dict(prefix=len(self.prefix),new=len(pending),branch=len(path),
                                ids=keys,winner=chosen,scores=vals,margin=sorted(vals)[-1]-sorted(vals)[-2],
                                prompt_sha=digest(json.dumps(self.prefix+pending).encode()),
                                hidden_sha=digest(hidden.contiguous().view(torch.uint8).numpy())))
                self.prefix.extend(pending)
                pending=[]
            pending.append(chosen)
            path.append(chosen)
            t=t[chosen]
        call=t[-1]
        text=self.tok.decode(path,skip_special_tokens=False,clean_up_tokenization_spaces=False)
        return dict(call=call,raw=text,emitted=path,trace=log,forced=len(path)-len(log),dropped_cache=discard,
                    wall_ns=time.perf_counter_ns()-start,cpu_ns=time.process_time_ns()-cpu)

if __name__=="__main__":
    modeldir,kind=sys.argv[1:]
    assert Path(modeldir).name==CONF["rev"] and kind in ("dense","slice","thin")
    torch.set_num_threads(4)
    torch.set_num_interop_threads(1)
    torch.manual_seed(0)
    model,tokenizer=load(modeldir)
    config=json.loads(input())
    start=time.perf_counter_ns()
    c=time.process_time_ns()
    engine=Engine(model,tokenizer,config,kind,Path.cwd())
    send(dict(engine.info,construction_ns=time.perf_counter_ns()-start,construction_cpu_ns=time.process_time_ns()-c))
    for request in sys.stdin:
        send(engine.step(json.loads(request)))
