"""Offline original teacher. No judge, history, online model lookup or tool dispatch."""
import hashlib, json, os, sys, time, resource
from pathlib import Path
import torch
import transformers
from transformers import AutoModelForCausalLM, AutoTokenizer

def digest(x):
    return hashlib.sha256(x).hexdigest()

def send(x):
    print(json.dumps(x, ensure_ascii=False, allow_nan=False, separators=(",",":")), flush=True)

def load(folder):
    tok=AutoTokenizer.from_pretrained(folder,local_files_only=True,trust_remote_code=False)
    net, report=AutoModelForCausalLM.from_pretrained(folder,dtype=torch.bfloat16,attn_implementation="sdpa",
                local_files_only=True,trust_remote_code=False,output_loading_info=True)
    assert not any(report.get(k) for k in ("unexpected_keys","missing_keys","mismatched_keys","error_msgs")), str(report)[:300]
    net.eval()
    config=net.config
    assert len(net.model.layers)==28 and config.model_type=="qwen3" and not config.use_sliding_window
    assert not net.training and all(p.device.type=="cpu" and p.dtype==torch.bfloat16 for p in net.parameters())
    assert digest(tok.chat_template.encode())=="a55ee1b1660128b7098723e0abcd92caa0788061051c62d51cbe87d9cf1974d8"
    assert net.lm_head.weight.data_ptr()==net.model.embed_tokens.weight.data_ptr()
    assert set(net.generation_config.eos_token_id)=={151643,151645}
    return net,tok

class Session:
    def __init__(self,net,tok):
        self.net,self.tok=net,tok
        self.prefix=[]
        self.kv=None

    @torch.inference_mode()
    def answer(self,req):
        t0=time.perf_counter_ns()
        cpu=time.process_time_ns()
        prompt=self.tok.apply_chat_template(req["messages"],tools=req["tools"],tokenize=False,
                                             add_generation_prompt=True,enable_thinking=False)
        tokens=self.tok.encode(prompt,add_special_tokens=False)
        assert tokens and tokens[-1]!=151645
        k=0
        for a,b in zip(tokens[:-1],self.prefix):
            if a!=b: break
            k+=1
        previous=len(self.prefix)
        if self.kv is not None:
            assert previous==self.kv.get_seq_length()
            if k==0: self.kv=None
            elif k<previous: self.kv.crop(k)
        self.prefix=tokens[:k]
        new=tokens[k:]
        stop="limit"
        out=[]
        logs=[]
        for _ in range(req["budget"]):
            if len(self.prefix)+len(new)>req["max_context"]:
                stop="context"
                break
            ids=torch.tensor([new],dtype=torch.long)
            a=time.perf_counter_ns()
            res=self.net(input_ids=ids,past_key_values=self.kv,use_cache=True,logits_to_keep=1)
            b=time.perf_counter_ns()
            self.kv=res.past_key_values
            z=res.logits[0,-1]
            assert z.numel()==self.net.config.vocab_size and torch.isfinite(z).all()
            win=z.argmax().item()
            vv=z.topk(2).values.float().tolist()
            logs.append([len(self.prefix),len(new),win,vv[0],vv[1],b-a,digest(z.contiguous().view(torch.uint8).numpy())])
            self.prefix.extend(new)
            if win in self.net.generation_config.eos_token_id:
                stop="eos"
                break
            out.append(win)
            new=[win]
        text=self.tok.decode(out,skip_special_tokens=False,clean_up_tokenization_spaces=False)
        return dict(text=text,stop=stop,n=len(tokens),cached=k,discarded=previous-k,
                    input_sha=digest(json.dumps(tokens,separators=(",",":")).encode()),
                    response_sha=digest(text.encode()),steps=logs,
                    cpu_ns=time.process_time_ns()-cpu,wall_ns=time.perf_counter_ns()-t0,
                    rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

def main():
    folder=Path(sys.argv[1])
    torch.set_num_threads(int(sys.argv[2]))
    torch.set_num_interop_threads(1)
    torch.manual_seed(0)
    net,tok=load(folder)
    setup={}
    if len(sys.argv)==4:
        import importlib
        sys.path.insert(0,str(Path(__file__).resolve().parent))
        setup=importlib.import_module(sys.argv[3]).install(net,tok)
    send(dict(arch=type(net).__name__,torch=torch.__version__,transformers=transformers.__version__,
              tokenizer=type(tok).__name__,width=net.config.hidden_size,ffn=net.config.intermediate_size,
              parameter_count=sum(p.numel() for p in net.parameters()),setup=setup,
              rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    session=None
    for line in sys.stdin:
        req=json.loads(line)
        if req["reset"]: session=Session(net,tok)
        send(session.answer(req))

if __name__=="__main__":
    main()
