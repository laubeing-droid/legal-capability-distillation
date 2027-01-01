"""Verify local-only metadata, all five approved logical objects, headers and exact BF16 tie.
Call with the directory containing the two snapshots under their revision names.
"""
import sys, json, hashlib, math
from pathlib import Path
ROOT=Path(__file__).resolve().parent
prior=json.loads((ROOT.parent/"language"/"models.json").read_text())["models"][0]
tok=prior["files"]["tokenizer.json"]
todo=[
 (prior["name"],prior["revision"],{k:(prior["files"][k]["bytes"],prior["files"][k]["sha256"]) for k in ("model.safetensors","tokenizer.json")}),
 ("CSHaitao/LegalOne-1.7B","5e46bfdbff46a5938d8dc871fc6b9db3f1f8008e",{
 "model.safetensors":(4063515640,"6332dda459122a33ea6d3d575cb52184aa6487eb85c4700665840c6da8f3693f"),
 "tokenizer.json":(tok["bytes"],tok["sha256"]),
 "tokenizer_config.json":(5404,"443bfa629eb16387a12edbf92a76f6a6f10b2af3b53d87ba1550adfcf45f7fa0")})]
def need(b):
    if not b: raise ValueError("identity or shape")
def sha(f):
    with f.open("rb") as s: return hashlib.file_digest(s,"sha256").hexdigest()
def verify(folder,name,rev,manifest):
    folder=Path(folder)/rev
    for f,(n,h) in manifest.items():
        need((folder/f).stat().st_size==n and sha(folder/f)==h)
    config=json.loads((folder/"config.json").read_bytes())
    path=folder/"model.safetensors"
    with path.open("rb") as stream:
        m=int.from_bytes(stream.read(8),"little")
        need(m<1_000_000)
        records=json.loads(stream.read(m))
        records.pop("__metadata__",None)
        end=0
        for item in sorted(records.values(),key=lambda r:r["data_offsets"][0]):
            i,j=item["data_offsets"]
            need(item["dtype"]=="BF16" and i==end and j-i==math.prod(item["shape"])*2)
            end=j
        need(path.stat().st_size==end+m+8)
        width=config["hidden_size"]
        need(config["tie_word_embeddings"] and config["num_hidden_layers"]==28)
        for l in range(28):
            for label,dim in (("mlp.gate_proj",config["intermediate_size"]),("mlp.up_proj",config["intermediate_size"]),
                              ("self_attn.q_proj",2048),("self_attn.k_proj",1024),("self_attn.v_proj",1024)):
                need(records[f"model.layers.{l}.{label}.weight"]["shape"]==[dim,width])
        def table(key):
            item=records[key]
            need(item["shape"]==[151936,width])
            a,b=item["data_offsets"]
            stream.seek(m+8+a)
            h=hashlib.sha256()
            for start in range(a,b,1<<20): h.update(stream.read(min(b-start,1<<20)))
            return h.hexdigest()
        left=table("model.embed_tokens.weight")
        right=table("lm_head.weight")
        need(left==right)
    return dict(name=name,revision=rev,files=manifest,weight_file_entries=len(records),bf16_elements=end//2,
                tied_unique=end//2-151936*width,embedding_equals_head=True,embedding_sha256=left,
                metadata={f:sha(folder/f) for f in ["config.json","tokenizer_config.json","generation_config.json","README.md"]})
if __name__=="__main__":
    print(json.dumps([verify(sys.argv[1],*a) for a in todo],sort_keys=True,indent=2))
