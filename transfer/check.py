"""Independent checks after extraction. Only public aggregates reach stdout."""
import json
import math
from pathlib import Path
import sys
import numpy as np


def require(value,msg):
    if not value:
        raise ValueError(msg)


def read(p):
    return json.loads(p.read_bytes())


def compare(a,b):
    if type(a) is not type(b):
        return False
    if isinstance(a,float):
        return math.isclose(a,b,rel_tol=1e-9,abs_tol=1e-11)
    if isinstance(a,dict):
        return a.keys()==b.keys() and all(compare(a[k],b[k]) for k in a)
    if isinstance(a,list):
        return len(a)==len(b) and all(compare(i,j) for i,j in zip(a,b))
    return a==b


def alternative(b4,work):
    src = b4/'observed/native'
    ctx = read(src/'context.json')
    teacher = read(src/'base_logits.choices')
    gram = read(b4/'kernel/kernel.json')
    g = dict(zip(gram['words'],range(96)))
    blocks = []
    # Explicit indicators indexed by raw strings, not the fit program's hashed keys.
    for i,case in enumerate(ctx):
        for j,x in enumerate(case['rows']):
            n = len(x['options'])
            f = []
            q = x['goal']
            for p,w in enumerate(x['options']):
                k = gram['base'][g[q]][g[w]]*1e-6
                jac = len(set(w).intersection(q))/len(set(w).union(q))
                f.append({('i',p):1,('size',n,p):1,('token',w):1,('pair',q,w):1,
                          ('jac',):jac,('k',):k,('k+',):max(k,0)})
            blocks.append((i,j,q,f,teacher[i]['scores'][j]))
    columns = sorted({k for *_,f,z in blocks for r in f for k in r})
    def designs(block):
        i,j,q,f,z = block
        x = np.array([[r.get(k,0.) for k in columns] for r in f])
        p = np.eye(len(x))-np.ones((len(x),len(x)))/len(x)
        return p@x,p@z
    matrices = list(map(designs,blocks))
    evidence = {}
    with (work/'logits/folds.jsonl').open() as stream:
        for s in stream:
            r = json.loads(s)
            if r['method']=='full':
                evidence[r['scheme'],r['case'],r['row']] = r
    errors = []
    for name,at in [('case',0),('goal',2)]:
        for val in set(b[at] for b in blocks):
            train = [m for r,m in zip(blocks,matrices) if r[at]!=val]
            x,y = zip(*train)
            # Augmented SVD least squares; no normal equations.
            a = np.vstack([*x,np.eye(len(columns))])
            b = np.concatenate([*y,np.zeros(len(columns))])
            coeff = np.linalg.lstsq(a,b,rcond=None)[0]
            for row,(xx,yy) in zip(blocks,matrices):
                if row[at]!=val:
                    continue
                h = xx@coeff
                p = np.exp(yy)/np.exp(yy).sum()
                v = np.exp(h)/np.exp(h).sum()
                kl = np.sum(p*np.log(p/v))
                r = evidence[name,row[0],row[1]]
                require(h.argmax()==r['selected'],'independent choice')
                errors.append(abs(float(kl)-r['kl']))
    require(len(errors)==80 and max(errors)<1e-11,'independent KL')
    return dict(scores_checked=len(errors),max_kl_discrepancy=max(errors))


def main(b4,work):
    frozen = Path(__file__).resolve().parent/'results'
    files = {}
    for folder,target,choices in [('logits','','comparison full position identity gram'),
                                  ('act','act','actions after before'),
                                  ('replay','','replay'),('action_replay','act','replay')]:
        for key in choices.split():
            files[work/folder/(key+'.json')] = frozen/target/(key+'.json')
        name = 'receipts.jsonl' if 'replay' in folder else 'folds.jsonl'
        files[work/folder/name] = frozen/target/name
    for p,q in [('b2/summary','b2'),('b3/summary','b3'),('ops/operators','operators'),
                ('model/landmarks','landmarks'),('blocked','blocked'),('certificates','certificates')]:
        files[work/(p+'.json')] = frozen/(q+'.json')
    equal = 0
    for a,b in files.items():
        if a.read_bytes()==b.read_bytes():
            equal += 1
            continue
        if a.suffix=='.jsonl':
            with a.open() as left,b.open() as right:
                require(all(compare(json.loads(s),json.loads(t)) for s,t in zip(left,right,strict=True)), a.name)
        else:
            require(compare(read(a),read(b)),a.name)
    print(json.dumps(dict(checked=len(files),byte_identical=equal,**alternative(b4,work))))


if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
