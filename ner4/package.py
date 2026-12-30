"""Store explicit coefficients, excluding all original BERT rows and reconstructible dense tables."""
from pathlib import Path
import os,sys,shutil
import numpy as np
from models import HERE,OLD,build
from teacher import load,sha,require,save
from infer import check_student

OUT=HERE/'results'
E='emb.weight'


def table(root,arm,A):
    from fit import teacher_rows
    import torch
    torch.set_num_threads(1)
    return (teacher_rows(root,arm=='shuffled')@torch.from_numpy(A)).numpy()


def save_arm(root,base,arm,winner):
    src=base/arm
    meta=load(src/'train.json')
    e=str(meta['epochs'])
    tag=arm+'-'+e
    dst=OUT/tag
    dst.mkdir()
    path=base/'models'/tag/'manifest.json'
    require(sha(path)==load(OUT/'locks.json')[tag],'manifest')
    shutil.copyfile(src/'train.json',dst/'train.json')
    shutil.copyfile(path,dst/'manifest.json')
    p=src/(e+'.npz')
    require(sha(p)==load(path)['weights_sha256']==meta['log'][-1]['sha256'],'coefficient file')
    if arm in ['free','natural'] or tag==winner:
        shutil.copyfile(p,dst/'weights.npz')
    if meta['model'][2] in ['lex','shuffled']:
        a=src/(e+'.adapter.npz')
        require(sha(a)==meta['log'][-1]['adapter'],'matrix')
        with np.load(a,allow_pickle=False) as r, np.load(p,allow_pickle=False) as z:
            A=r['A']
            fused=z[E]
            # Retain the fused values only where a token-specific term is needed.
            # The remainder is exactly computable from the small shared map, with no correction.
            default=table(root,arm,A)
            ix=np.where(np.any(default.view('u4')!=fused.view('u4'),axis=1))[0]
            tail={k:v for k,v in z.items() if k!=E}
            require(z.files==[E]+list(tail) and 0<len(ix)<3000,'unexpected dense update')
            np.savez_compressed(dst/'map.npz',A=A,ix=ix,known=fused[ix],**tail)
            print(tag,len(ix),flush=True)


def restore(root,tag,out):
    src=OUT/tag
    require(sha(src/'manifest.json')==load(OUT/'locks.json')[tag],'manifest')
    arm=tag.split('-')[0]
    out.mkdir(mode=0o700)
    dst=out/'weights.npz'
    if (src/'map.npz').exists():
        with np.load(src/'map.npz',allow_pickle=False) as z:
            default=table(root,arm,z['A'])
            default[z['ix']]=z['known']
            w={E:default,**{k:v for k,v in z.items() if k not in ['A','ix','known']}}
            np.savez_compressed(dst,**w)
    else:
        shutil.copyfile(src/'weights.npz',dst)
    require(sha(dst)==load(src/'manifest.json')['weights_sha256'],'reconstitution')
    with np.load(dst,allow_pickle=False) as z:
        w=dict(z)
        if arm=='natural':
            with np.load(OLD/'tune/weights.npz',allow_pickle=False) as tuned:
                require(all(np.array_equal(w[k],tuned[k]) for k in tuned if k!=E),'other layers')
                kept=tuned[E].any(1)
                require(np.array_equal(w[E][kept],tuned[E][kept]),'known rows')
        build(w,out/'s1.onnx')
    shutil.copyfile(src/'manifest.json',out/'manifest.json')
    check_student(out,root)
    print('verified',tag,sha(dst),flush=True)


if __name__=='__main__':
    os.umask(0o077)
    mode=sys.argv[1]
    root,base=map(Path,sys.argv[2:])
    labels=['pilot-8','natural-12','free-8','lex-8','shuffled-8','long-8','wide-8']
    if mode=='store':
        for tag in labels:
            save_arm(root,base,tag.split('-')[0],load(OUT/'selection.json')['winner'])
    elif mode=='rebuild':
        base.mkdir(mode=0o700)
        for tag in labels:
            restore(root,tag,base/tag)
    else:
        raise ValueError('store or rebuild')
