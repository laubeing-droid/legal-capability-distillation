"""Audit a newly reconstructed evaluation against recorded outputs. Never compare timings."""
from pathlib import Path
import sys
import tempfile
import shutil
import numpy as np
from teacher import load,save,sha,require,SHA
from local import main as local
from infer import check_student
from evaluate import read

HERE=Path(__file__).resolve().parent
RESULTS=HERE/'results'


def audit(dest,out):
    files={}
    def same(p,q):
        h=sha(p)
        require(h==sha(q),'replay mismatch '+str(q.relative_to(RESULTS)))
        files[str(q.relative_to(RESULTS))]=h
    arms={}
    for path in sorted(RESULTS.glob('*/weights.npz')):
        name=path.parent.name
        folder=dest/('exp-'+name)
        same(folder/'manifest.json',path.parent/'manifest.json')
        model,tau=check_student(folder,folder)
        arms[name]=dict(sha256=sha(model),bytes=model.stat().st_size,
                        package_bytes=sum(p.stat().st_size for p in folder.iterdir()))
        with np.load(path,allow_pickle=False) as w:
            require(sum(x.size for x in w.values())==697927,'parameter count')
    groups={}
    for suffix,name in [('', 'first'),('2','second'),('3','third')]:
        root=RESULTS/name
        trial=dest/('trial'+suffix)
        scored=dest/('scored'+suffix)
        for f in ['scores.json','cases.jsonl']+(['relations.json'] if not suffix else []):
            same(scored/f,root/f)
        same(dest/('holdout'+suffix)/'summary.json',RESULTS/('holdout'+suffix+'.json'))
        cost=load(root/'cost.json')
        groups[name]={}
        for k,v in cost.items():
            if k=='rules':
                continue
            p=trial/k
            require(v['model_sha256']==(SHA if k=='teacher' else arms[k]['sha256']),'wrong arm')
            require(sha(p/'raw.npz')==v['raw_sha256'] and sha(p/'pred.jsonl')==v['pred_sha256'],'raw outputs')
            groups[name][k]=dict(raw=v['raw_sha256'],decisions=v['pred_sha256'])
        # Independent set arithmetic on the archived details. No inference or evaluation imports for this count.
        records=read(root/'cases.jsonl')
        for subset,scores in load(root/'scores.json').items():
            rows=[r for r in records if r['group'].split('/')[0]==subset]
            for k,item in scores['metrics'].items():
                tp=sum(len(x['arms'][k]['hits']) for x in rows)
                fp=sum(len(x['arms'][k]['extra']) for x in rows)
                fn=sum(len(x['gold']) for x in rows)-tp
                require([tp,fp,fn]==[item['exact'][j] for j in ['tp','fp','fn']],'count discrepancy')
        n=load(trial/'native.json')
        for k,v in load(root/'native.json').items():
            for field in ('docs','tokens','spans','orphans','divergent','disDocs'):
                require(n[k][field]==v[field],'native check')
    for f,g in [('batch.json','batch-all.json'),('collision.json','collision.json'),('row_check.json','row_check.json')]:
        same(dest/f,RESULTS/g)
    rejected=[]
    def reject(tag,fn):
        try:
            fn()
        except (ValueError,FileNotFoundError):
            rejected.append(tag)
            return
        raise AssertionError(tag)
    with tempfile.TemporaryDirectory() as d:
        folder=Path(d)/'test'
        shutil.copytree(dest/'exp-tune',folder)
        import io
        inp=sys.stdin
        try:
            sys.stdin=io.StringIO('对方表示同意调解。')
            require(local('tune',folder)['status']=='REVIEW_REQUIRED','review')
        finally:
            sys.stdin=inp
        reject('wrong manifest',lambda:local('mix',folder))
        reject('blank',lambda:infer(folder,''))
        reject('too long',lambda:infer(folder,'一'*511))
        with (folder/'s1.onnx').open('r+b') as f:
            b=f.read(1)
            f.seek(0)
            f.write(bytes([b[0]^1]))
        reject('flipped byte',lambda:check_student(folder,folder))
        (folder/'s1.onnx').rename(folder/'s1.off')
        reject('missing model',lambda:check_student(folder,folder))
    save(out,dict(models=arms,files=files,traces=groups,fail_closed=rejected))
    print(len(arms),'models,',sum(map(len,groups.values())),'raw and decision pairs,',
          len(files),'artifacts,',len(rejected),'rejections')


def infer(folder,x):
    from infer import infer_one
    return infer_one(folder,folder,x)


if __name__=='__main__':
    audit(*map(Path,sys.argv[1:]))
