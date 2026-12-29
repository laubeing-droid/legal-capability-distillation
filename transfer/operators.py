"""Compute matrix errors over the entire finite domain. No fake activations."""
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys
import numpy as np
from fit import PINS, check, dump, read


def quantize(x):
    # Each column has its own scale. Use the actual serialized FP32 scale.
    scale = (np.max(np.abs(x),axis=0)/127).astype('<f4')
    scale[scale==0] = 1.
    q = np.clip(np.rint(x/scale),-127,127).astype('i1')
    return q,scale


def sv(a,b):
    # Nonzero singular values of a @ b.T, via two thin QR decompositions.
    return np.linalg.svd(np.linalg.qr(a,mode='r')@np.linalg.qr(b,mode='r').T,
                         compute_uv=False)


def adapter(b4):
    raw = (b4/'adapter/adapter_model.safetensors').read_bytes()
    check(sha256(raw).hexdigest()==PINS['archive']['adapter/adapter_model.safetensors'],'adapter')
    c = read(b4,'adapter/adapter_config.json')
    check(c['target_modules']==['layers.23.mlp.down_proj'] and c['r']==8 and
          not c['use_dora'] and not c['use_rslora'] and not c['fan_in_fan_out'],'adapter type')
    off = 8+struct.unpack('<Q',raw[:8])[0]
    header = json.loads(raw[8:off])
    prefix = 'base_model.model.model.language_model.layers.23.mlp.down_proj.lora_'

    def get(side):
        meta = header[prefix+side+'.weight']
        check(meta['dtype']=='F32','adapter dtype')
        p,q = meta['data_offsets']
        return np.frombuffer(raw[off+p:off+q],dtype='<f4').reshape(meta['shape']).astype('f8')

    a,b = get('A').T,get('B')
    check((a.shape,b.shape)==((3584,8),(1024,8)), 'shape')
    factor = c['lora_alpha']/c['r']
    s = sv(factor*b,a)
    stats = dict(original_file_bytes=len(raw),alpha_over_rank=factor,
                 A_shape=list(a.T.shape),B_shape=list(b.shape),singular_values=s.tolist(),
                 zeros_A=int(np.sum(a==0)),zeros_B=int(np.sum(b==0)),truncations={})
    for r in (1,2,4,6,8):
        stats['truncations'][r] = dict(relative_frob=float(np.linalg.norm(s[r:])/np.linalg.norm(s)),
                    operator_error=float(s[r]) if r<len(s) else 0.)
    # Work on the difference itself, avoiding cancellation of large squared norms.
    def error(aa,bb):
        e = sv(factor*np.column_stack([b,-bb]),np.column_stack([a,aa]))
        return dict(relative_frob=float(np.linalg.norm(e)/np.linalg.norm(s)),operator_error=float(e[0]))

    qa,sa = quantize(a)
    qb,sb = quantize(b)
    stats['int8'] = error(qa*sa.astype('f8'),qb*sb.astype('f8'))
    stats['int8']['bytes_excl_header'] = qa.nbytes+qb.nbytes+sa.nbytes+sb.nbytes
    stats['prune_below_median_each_factor'] = error(
        *(x*(np.abs(x)>=np.median(np.abs(x))) for x in (a,b)))
    check(error(a,b)['operator_error']<1e-12,'QR residual')
    return stats


def gram(b4,out):
    d = read(b4,'kernel/kernel.json')
    words = d['words']
    raw = np.array(d['base'],dtype=float)/1e6
    n = len(words)
    mask = ~np.eye(n,dtype=bool)
    check(n==96 and raw.shape==(n,n),'size')
    K = (raw+raw.T)*.5
    l,v = np.linalg.eigh(K)
    order = np.argsort(-l)
    l,v = l[order],v[:,order]
    # Canonicalize signs for storage on a single BLAS build.
    v *= np.sign(v[np.argmax(abs(v),axis=0),np.arange(n)])
    X = v*np.sqrt(np.maximum(l,0.))
    def nearest(m):
        return np.where(mask,m,-np.inf).argmax(1)
    target = nearest(raw)

    def measure(m):
        dif = (m-raw)[mask]
        return dict(relative_offdiag=float(np.linalg.norm(dif)/np.linalg.norm(raw[mask])),
                    max_absolute=float(np.max(abs(dif))),mae=float(np.mean(abs(dif))),
                    nearest=int(np.sum(nearest(m)==target)))

    chars = np.array([[len(set(x)&set(y))/len(set(x)|set(y)) for y in words] for x in words])
    result = dict(size=n,asymmetry=float(np.max(abs(raw.T-raw))),
                  smallest_eigenvalue=float(l[-1]),negative=int(np.sum(l<0)),
                  offdiagonal_pairs=n*(n-1)//2,
                  zero_count=int(np.sum(raw[mask]==0)),character=measure(chars),
                  shifted=measure(np.roll(np.roll(raw,1,0),1,1)),ranks={})
    for rank in (1,2,4,8,16,32,64,96):
        z = X[:,:rank]
        q,scale = quantize(z)
        data = scale.tobytes()+q.tobytes()
        path = out/('rank%d.bin'%rank)
        path.write_bytes(data)
        restored = decode(path,n,rank)
        result['ranks'][rank] = dict(fp64=measure(z@z.T),int8=measure(restored@restored.T),
                                    value_bytes=len(data))
    return result


def decode(path,n,r):
    data = path.read_bytes()
    check(len(data)==(4+n)*r,'factor length')
    return (np.frombuffer(data,dtype='i1',offset=4*r).reshape(n,r)*
            np.frombuffer(data,dtype='<f4',count=r).astype('f8'))


if __name__=='__main__':
    b4,out = map(Path,sys.argv[1:])
    out.mkdir(mode=0o700)
    dump(out/'operators.json',dict(adapter=adapter(b4),base=gram(b4,out)))
