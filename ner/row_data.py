"""Unlabeled, artificial lexical probes. Balanced coverage, not independent cases or gold."""
from pathlib import Path
import random
import sys
import time
import resource
import numpy as np
from teacher import verify,require,save,sha,SHA,MODEL,session,run,load
from codec import Codec
from distill_inputs import SUR,GIVEN,WORDS

HERE=Path(__file__).resolve().parent


def generate(root):
    # Enumerate the standard GB2312 character set. Do not select tokens on any test set.
    p=HERE/'results/tune/weights.npz'
    require(sha(p)==load(p.parent/'manifest.json')['weights_sha256'],'parent')
    with np.load(p,allow_pickle=False) as w:
        used=w['emb.weight'].any(1)
    codec=Codec(root/'vocab.txt')
    chars=[]
    for row in range(0xb0,0xf8):
        for col in range(0xa1,0xff):
            char=bytes([row,col]).decode('gb2312','ignore')
            if char in codec.vocab and not used[codec.vocab[char]]:
                chars.append(char)
    rng=random.Random(77201)
    pick=rng.choice
    texts=[]
    for mode in range(4):
        rng.shuffle(chars)
        groups=[]
        for i in range(0,len(chars),2):
            x,y=chars[i],chars[(i+1)%len(chars)]
            if mode==0:
                clause=pick(['关于','提到','询问','查明','联系','通知','访问','据'])+x+y+pick(['的问题','一事','的说明','的情况',''])
            elif mode==1:
                clause=pick(['经办人','根据','原告','由','与','委托','收到'])+pick(SUR)+x+y+pick(['提交','签字','到场','陈述','主张'])
            elif mode==2:
                clause=pick(['调查','送至','由','交付','拨付'])+x+y+pick(['公司','路','银行','厂','商店','街','医院','村'])
            else:
                clause=pick(['附','涉及','未','讨论','关于','有无','遭到','因','反对'])+x+y+pick(['行为','损失','费用','情况','事实','现象','问题'])
            groups.append(clause)
        texts.extend('，'.join(groups[k:k+3])+'。' for k in range(0,len(groups),3))
    require(len(set(texts))==len(texts),'duplicate probes')
    return texts,len(chars)


def collect(root,out):
    verify(root)
    out.mkdir(mode=0o700)
    tick=time.perf_counter()
    cpu=time.process_time()
    texts,n=generate(root)
    tok=Codec(root/'vocab.txt')
    rows=[tok.encode(x) for x in texts]
    ix=sorted(range(len(rows)),key=lambda i:len(rows[i][0]))
    zs=[None]*len(rows)
    s=session(root/MODEL,3)
    for k in range(0,len(ix),16):
        selected=ix[k:k+16]
        for i,z in zip(selected,run(s,[rows[j][0] for j in selected]),strict=True):
            zs[i]=z
    p=out/'rows.npz'
    np.savez(p,ids=np.concatenate([x for x,y in rows]),sizes=[len(x) for x,y in rows],
             offsets=np.concatenate([y for x,y in rows]),scores=np.concatenate(zs))
    m=dict(teacher=SHA,source=sha(__file__),chars=n,data={'rows':dict(rows=len(zs),sha256=sha(p),
           tokens=sum(len(z)-2 for z in zs))},wall_s=time.perf_counter()-tick,cpu_s=time.process_time()-cpu,
           rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    save(out/'measure.json',m)
    print(m)


if __name__=='__main__':
    collect(*map(Path,sys.argv[1:]))
