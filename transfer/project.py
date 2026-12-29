"""Fit only the anchor block and cross-block. No archive or evaluation code."""
import json
from pathlib import Path
import sys
import numpy as np


def project(observed):
    if set(observed) != {'A','C','ids'}:
        raise ValueError('unexpected input')
    a,c = [np.asarray(observed[k],dtype=float)/1e6 for k in ('A','C')]
    if a.shape!=(32,32) or c.shape!=(64,32) or not np.array_equal(a,a.T):
        raise ValueError('block shapes')
    s,u = np.linalg.eigh(a)
    if min(s) <= 0:
        raise ValueError('singular anchors')
    b = c @ ((u/np.sqrt(s)) @ u.T)
    scales = (np.max(abs(b),axis=0)/127).astype('<f4')
    q = np.clip(np.rint(b/scales),-127,127).astype('i1')
    if not np.allclose(b@b.T, c@np.linalg.solve(a,c.T), atol=1e-12,rtol=0):
        raise ValueError('projection')
    return b, dict(ids=observed['ids'],q=q.tolist(),scale=scales.tolist())


if __name__=='__main__':
    source, dest = map(Path,sys.argv[1:])
    dest.mkdir(mode=0o700)
    b,params = project(json.loads(source.read_bytes()))
    np.save(dest/'fp64.npy',b,allow_pickle=False)
    (dest/'landmarks.json').write_text(json.dumps(params,separators=(',',':'),allow_nan=False)+'\n')
