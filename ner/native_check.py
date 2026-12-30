"""Pass only frozen unlabeled inputs and recorded output to native LCA modules."""
from pathlib import Path
import sys
import subprocess
import json
import numpy as np
from teacher import load,sha,require,save,MODEL
from codec import Codec
from infer import fixture

HERE=Path(__file__).resolve().parent


def check(root,inputs,trial,out):
    lock=fixture(inputs)
    docs=[json.loads(s)['text'] for s in inputs.read_text().splitlines()]
    tok=Codec(root/'vocab.txt')
    results={}
    for arm in ['teacher','mix','mask']+(['tune'] if lock['second'] else [])+(['rows'] if lock.get('third') else []):
        asset=root if arm=='teacher' else trial.parent/('exp-'+arm)
        ref=root/'manifest.json' if arm=='teacher' else HERE/'results'/arm/'manifest.json'
        model=asset/(MODEL if arm=='teacher' else 's1.onnx')
        path=trial/arm
        meta=load(path/'cost.json')
        require(meta['model_sha256']==sha(model) and meta['raw_sha256']==sha(path/'raw.npz'),'receipt')
        with np.load(path/'raw.npz',allow_pickle=False) as r:
            scores=np.split(r['scores'],np.cumsum(r['sizes'])[:-1])
        rows=[json.loads(s) for s in (path/'pred.jsonl').read_text().splitlines()]
        data=''.join(json.dumps(dict(text=x,ids=tok.encode(x)[0],z=z.tolist(),
                 entities=row['entities'],greedy=row['argmax_entities']))+'\n'
                 for x,z,row in zip(docs,scores,rows,strict=True))
        raw=subprocess.run(['node',str(HERE/'native.ts'),str(asset),str(ref)],input=data,
                           text=True,stdout=subprocess.PIPE,check=True)
        results[arm]=json.loads(raw.stdout)
        require(results[arm]['docs']==lock['docs'],'incomplete native review')
        print(arm,results[arm])
    save(out,results)


if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
