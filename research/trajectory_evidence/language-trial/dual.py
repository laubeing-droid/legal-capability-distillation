"""Independent check of origin, coefficient derivation and runner-up gap.
Uses the duplicated readout table, exact score inequalities and minimum exchange cycle.
No training, model inference or source lookup. Original weights stay local.
"""
from pathlib import Path
import hashlib
import json
import os
import struct
import sys
from tokenizers import Tokenizer

ROOT=Path(__file__).resolve().parent


def check(test):
    if not test: raise ValueError("identity or assignment")


def origin(snap,entry,out):
    folder=snap/entry["revision"]
    x=json.loads(out.read_bytes())
    check(x["revision"]==entry["revision"])
    for name in ("tokenizer.json","model.safetensors"):
        size,digest=entry["files"][name]
        with (folder/name).open("rb") as f:
            check(os.fstat(f.fileno()).st_size==size and hashlib.file_digest(f,"sha256").hexdigest()==digest)
    tok=Tokenizer.from_file(str(folder/"tokenizer.json"))
    chars=sorted(set("七四一五二九六三零八"))+list("0123456789")
    check([tok.decode([z]) for z in x["ids"]]==chars and len(set(x["ids"]))==20)
    with (folder/"model.safetensors").open("rb") as f:
        h=struct.unpack("<Q",f.read(8))[0]
        obj=json.loads(f.read(h))["lm_head.weight"]
        n,d=obj["shape"]
        check(obj["dtype"]=="BF16" and x["tensor_bytes"]==40*d)
        def row(i):
            check(0<=i<n)
            f.seek(8+h+obj["data_offsets"][0]+2*d*i)
            # Extend each BF16 to FP32 before the exact power-of-two shift.
            buf=f.read(2*d)
            return [int(struct.unpack("<f",b"\x00\x00"+buf[k:k+2])[0]*2**133) for k in range(0,2*d,2)]
        table=[row(i) for i in x["ids"]]
    def centered(g):
        return [[sum(v-w for w in col) for col,v in zip(zip(*g),vals)] for vals in g]
    def dot(a,b):
        return sum(m*n for m,n in zip(a,b,strict=True))
    score=x["scores"]
    for a,s in zip(centered(table[:10]),score,strict=True):
        for b,v in zip(centered(table[10:]),s,strict=True):
            u=10**6*dot(a,b)
            z=dot(a,a)*dot(b,b)
            check(type(v) is int and z>0 and u*v>=0 and v*v*z<=u*u<(abs(v)+1)**2*z)
    p=x["selected"]
    check(sorted(p)==list(range(10)) and x["greedy"]==[r.index(max(r)) for r in score])
    best=sum(r[i] for r,i in zip(score,p))
    # Edge i->j takes row j's assigned column instead of i's.
    edge=[[r[k]-r[j] for j in p] for r,k in zip(score,p)]
    dists=[r[:] for r in edge]
    for k in range(10):
        dists=[[min(dists[i][j],dists[i][k]+dists[k][j]) for j in range(10)] for i in range(10)]
    check(all(dists[i][i]==0 for i in range(10)))
    gap=min(edge[i][j]+dists[j][i] for i in range(10) for j in range(10) if i!=j)
    check(best==x["objective"] and gap>0 and best-gap==x["second"])
    return dict(revision=x["revision"],checked_scores=100,gap=gap,
                code_sha=hashlib.sha256(bytes(p)).hexdigest(),file_sha=hashlib.sha256(out.read_bytes()).hexdigest(),
                robust_to_truncation=gap>=20)


if __name__=="__main__":
    evidence=[origin(Path(sys.argv[1]),x,Path(f)) for x,f in zip(
              json.loads((ROOT/"inventory.json").read_bytes()),sys.argv[2:],strict=True)]
    print(json.dumps(evidence,sort_keys=True))
