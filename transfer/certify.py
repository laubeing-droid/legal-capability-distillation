"""Post-hoc identifiability check. Does every unit-diagonal PSD completion agree?"""
import json
from pathlib import Path
import sys
import numpy as np
from fit import check, dump,read
from relation import term_id


def certify(b4,observations,params):
    obs = json.loads(observations.read_bytes())
    p = json.loads(params.read_bytes())
    check(obs['ids']==p['ids'],'dictionary')
    a = np.asarray(obs['A'])/1e6
    c = np.asarray(obs['C'])/1e6
    projected = c@np.linalg.solve(a,c.T)
    check(np.linalg.eigvalsh(a)[0]>0,'anchors must be positive definite')
    residual = 1.-np.diag(projected)
    check(min(residual)>=0,'impossible diagonal')
    radius = np.sqrt(np.outer(residual,residual))
    lower,upper = projected-radius,projected+radius
    q = np.asarray(p['q'])*np.asarray(p['scale'])
    estimate = q@q.T
    np.fill_diagonal(estimate,-np.inf)
    winner = estimate.argmax(1)
    proven,ambiguous,witnesses = [],[],[]
    for i,j in enumerate(winner):
        others = [v for v in range(len(q)) if v not in (i,j)]
        k = max(others,key=lambda v:upper[i,v])
        if lower[i,j]>upper[i,k]+1e-10:
            proven.append(i)
        else:
            # Complete the residual by one signed rank-one factor. No calls or simulated runs.
            r = np.sqrt(residual)
            r[j] *= -1
            alternative = projected+np.outer(r,r)
            check(alternative[i,k]>alternative[i,j]+1e-10,'tie needs separate treatment')
            check(np.allclose(np.diag(alternative),1.),'unit diagonal')
            ambiguous.append(i)
            witnesses.append(dict(i=i,selected=int(j),possible_better=k,
                                   gap=float(alternative[i,k]-alternative[i,j])))
    # Reveal the true held block only after constructing every certificate.
    g = read(b4,'kernel/kernel.json')
    order = np.argsort([term_id(x) for x in g['words']])
    full = np.asarray(g['base'])[np.ix_(order,order)]/1e6
    check(np.all(np.diag(full)==1.) and np.linalg.eigvalsh(full)[0]>0,'assumptions')
    check(np.array_equal(full[:32,:32],a) and np.array_equal(full[32:,:32],c),'observed blocks')
    actual = full[32:,32:].copy()
    check(np.all(actual>=lower-1e-10) and np.all(actual<=upper+1e-10),'envelope')
    np.fill_diagonal(actual,-np.inf)
    check(all(actual[i].argmax()==winner[i] for i in proven),'false certificate')
    return dict(guaranteed=proven,not_identified=len(ambiguous),counterexamples=witnesses,
                min_residual=float(min(residual)),max_residual=float(max(residual)))


if __name__=='__main__':
    root,obs,params,out = map(Path,sys.argv[1:])
    check(not out.exists(),'exists')
    dump(out,certify(root,obs,params))
