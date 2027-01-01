"""One frozen cross-script coefficient extraction. No supervised pairs or legal materials.
In the existing isolated tokenizer environment: symbols.py SNAPSHOT NEW_PRIVATE_JSON
"""
import hashlib
import json
import math
import os
from pathlib import Path
import struct
import sys
import time
import resource

# Two independent alphabets. Glyph order follows Unicode, not numerical order.
GLYPHS="一七三九二五八六四零"
TARGET="0123456789"
UNITS={"千":1000,"百":100,"十":10}


def need(ok,reason):
    if not ok: raise ValueError(reason)


def coefficient(s,values):
    """Place grammar is manual. Values need not be the correct permutation."""
    pending=None
    acc=0
    for c in s:
        if c in UNITS:
            acc+=(1 if pending is None else pending)*UNITS[c]
            pending=None
        else:
            if c not in GLYPHS: return None
            pending=(0 if pending is None else pending*10)+values[GLYPHS.index(c)]
    return acc+(0 if pending is None else pending)


def bf16(x):
    # Exact integer units of 2**-133. No floating reductions or rounding-mode dependence.
    e=(x>>7)&255
    need(e!=255,"nonfinite")
    a=(x&127)+(128 if e else 0)
    return (-a if x>>15 else a)<<max(0,e-1)


def center(rows):
    totals=list(map(sum,zip(*rows,strict=True)))
    return [[len(rows)*x-s for x,s in zip(r,totals,strict=True)] for r in rows]


def similarity(x,y):
    num=sum(a*b for a,b in zip(x,y,strict=True))
    den=sum(a*a for a in x)*sum(b*b for b in y)
    need(den>0,"zero norm")
    mag=math.isqrt((10**12*num*num)//den)
    return -mag if num<0 else mag


def assign(scores):
    # For each used column mask retain the two best distinct paths, including ties.
    memo={0:[(0,())]}
    for row in scores:
        states={}
        for mask,paths in memo.items():
            for j,w in enumerate(row):
                if mask>>j&1: continue
                bucket=states.setdefault(mask|(1<<j),[])
                bucket.extend((s+w,p+(j,)) for s,p in paths)
        memo={m:sorted(group,key=lambda x:(-x[0],x[1]))[:2] for m,group in states.items()}
    return memo[(1<<len(scores))-1]


def derive(folder):
    from tokenizers import Tokenizer
    manifest=json.loads(Path(__file__).with_name("inventory.json").read_bytes())
    spec=next(m for m in manifest if m["revision"]==folder.name)
    for name in ("model.safetensors","tokenizer.json"):
        size,h=spec["files"][name]
        with (folder/name).open("rb") as f:
            need(os.fstat(f.fileno()).st_size==size and hashlib.file_digest(f,"sha256").hexdigest()==h,"freeze")
    tok=Tokenizer.from_file(str(folder/"tokenizer.json"))
    ids=[]
    need(GLYPHS=="".join(sorted(set(GLYPHS))) and len(GLYPHS)==len(TARGET),"alphabet")
    for c in GLYPHS+TARGET:
        nums=tok.encode(c,add_special_tokens=False).ids
        need(len(nums)==1 and tok.decode(nums)==c,"not single token")
        ids.append(nums[0])
    need(len(set(ids))==20,"collision")
    rows=[]
    with (folder/"model.safetensors").open("rb") as f:
        size=int.from_bytes(f.read(8),"little")
        t=json.loads(f.read(size))["model.embed_tokens.weight"]
        n,d=t["shape"]
        need(n==151936 and t["dtype"]=="BF16" and max(ids)<n,"input table")
        for i in ids:
            f.seek(8+size+t["data_offsets"][0]+2*i*d)
            rows.append([bf16(x) for x, in struct.iter_unpack("<H",f.read(2*d))])
    a,b=center(rows[:10]),center(rows[10:])
    scores=[[similarity(x,y) for y in b] for x in a]
    (s,p),(r,_)=assign(scores)
    need(s>r,"assignment tie")
    return dict(revision=folder.name,tensor_bytes=2*20*d,ids=ids,scores=scores,objective=s,second=r,
                selected=p,greedy=[row.index(max(row)) for row in scores])


if __name__=="__main__":
    os.umask(0o077)
    begin=time.perf_counter_ns()
    cpu=time.process_time_ns()
    result=derive(Path(sys.argv[1]))
    result.update(cpu_ns=time.process_time_ns()-cpu,wall_ns=time.perf_counter_ns()-begin,
                  rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    with Path(sys.argv[2]).open("x") as f:
        json.dump(result,f,sort_keys=True)
