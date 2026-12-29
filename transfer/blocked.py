"""Two separate entry points for preparing blocks and scoring frozen predictions."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import numpy as np
from fit import read,check,dump
from relation import score,term_id


def split(b4):
    g = read(b4,'kernel/kernel.json')
    ids = [term_id(w) for w in g['words']]
    check(len(set(ids))==96,'term collisions')
    rank = np.argsort(ids)
    order = [g['words'][i] for i in rank]
    matrix = np.asarray(g['base'])[np.ix_(rank,rank)]
    return order[32:],dict(A=matrix[:32,:32].tolist(),C=matrix[32:,:32].tolist(),
                           ids=list(sorted(ids)[32:])),matrix[32:,32:]/1e6


def prepare(b4,path):
    check(not path.exists(),'exists')
    dump(path,split(b4)[1])


def evaluate(b4,seen,model,out):
    words,obs,y = split(b4)
    check(obs==json.loads(seen.read_bytes()),'training block')
    fp = np.load(model/'fp64.npy',allow_pickle=False)
    source = model/'landmarks.json'
    p = json.loads(source.read_bytes())
    check(obs['ids']==p['ids'],'order')
    approx = np.array([[score(p,i,j) if i!=j else 0 for j in range(64)] for i in range(64)])
    a,c = (np.array(obs[k])/1e6 for k in ['A','C'])
    mu = a[~np.eye(32,dtype=bool)].mean()
    means = c.mean(1)
    char = np.array([[len(set(x)&set(z))/len(set(x)|set(z)) for z in words] for x in words])
    methods = dict(anchor_average=np.full((64,64),mu),row_effect=means[:,None]+means[None,:]-mu,
                   character=char,fp64=fp@fp.T,int8=approx,shift=np.roll(approx,(1,1),(0,1)))
    pairs = np.triu_indices(64,k=1)

    def nearest(m):
        return np.where(np.eye(64,dtype=bool),-np.inf,m).argmax(1)

    target = nearest(y)
    result = {}
    for name,m in methods.items():
        e = (m-y)[pairs]
        result[name] = dict(mae=float(abs(e).mean()),max_error=float(abs(e).max()),
                            relative_frobenius=float(np.linalg.norm(e)/np.linalg.norm(y[pairs])),
                            nearest=int(sum(nearest(m)==target)),
                            missed=np.flatnonzero(nearest(m)!=target).tolist())
    check(not out.exists(),'exists')
    dump(out,dict(scores=result,training_sha256=sha256(seen.read_bytes()).hexdigest(),
                  params_sha256=sha256(source.read_bytes()).hexdigest(),pairs=len(pairs[0]),
                  teacher_ties=int(sum((y==y[np.arange(64),target][:,None]).sum(1)>1))))
    for k,v in result.items():
        print(k,v['nearest'],v['mae'],v['relative_frobenius'])


if __name__=='__main__':
    {'prepare':prepare,'evaluate':evaluate}[sys.argv[1]](*map(Path,sys.argv[2:]))
