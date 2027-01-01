"""Connect the private, independently checked integer scores to the row-gap condition."""
import json,hashlib,sys
from pathlib import Path
def rowgap(f,z):
    b=Path(f).read_bytes()
    if hashlib.sha256(b).hexdigest()!=z["file_sha"]:raise ValueError("different coefficient file")
    x=json.loads(b)
    p=x["selected"]
    if x["greedy"]!=p or sorted(p)!=list(range(10)): raise ValueError("not row-wise")
    separation=min(s[w]-s[i] for s,w in zip(x["scores"],p,strict=True) for i in range(10) if i!=w)
    if separation<=0: raise ValueError("no strict separation")
    return dict(revision=z["revision"],code_sha=z["code_sha"],gap=separation,
                integer_radius=(separation-1)//2,competitors=90)

if __name__=="__main__":
    print(json.dumps([rowgap(f,z) for f,z in zip(sys.argv[2:],json.loads(Path(sys.argv[1]).read_bytes()),
                                               strict=True)],sort_keys=True))
