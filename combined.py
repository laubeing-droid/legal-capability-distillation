"""P. Freeze new cross-check work by metadata, without reading document bodies."""
import argparse,json,os,re,subprocess
from pathlib import Path
from urllib.parse import quote
from obtain import git, REV, REMOTE, dump, fetch, sha

def catalogue(base):
    known={r['git_blob'] for prefix in ('','case_','period_') for r in
           json.loads((base/(prefix+'metadata.json')).read_bytes())}
    cache=base/'upstream.git'
    assert git(cache,'remote','get-url','origin').decode().strip()==REMOTE+'.git'
    assert git(cache,'rev-parse','HEAD').decode().strip()==REV
    rows=[]
    for entry in git(cache,'ls-tree','-rz',REV,'--','司法解释/').decode().split('\0'):
        if not entry:
            continue
        meta,path=entry.split('\t')
        mode,kind,oid=meta.split()
        name=Path(path).name
        full=re.fullmatch(r'最高人民法院关于审理(.+?)案件(.*)\(202[1-5]-\d\d-\d\d\)\.md',name)
        if (not full or oid in known or not re.search('纠纷|侵权|损害赔偿|执行异议|知识产权|专利|责任',full[1])
            or re.search('行政|刑事|国家赔偿',full[1])):
            continue
        assert (mode,kind)==('100644','blob')
        rows.append(dict(title=name.rsplit('(',1)[0],path=path,git_blob=oid,
                         url=f'{REMOTE}/blob/{REV}/{quote(path)}'))
    assert len(rows)==len(set(r['title'] for r in rows))>0
    return rows

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('base',type=Path)
    ap.add_argument('--read',action='store_true')
    a=ap.parse_args()
    base=a.base.resolve()
    os.umask(0o077)
    if any((p/'.git').exists() for p in [base,*base.parents] if p!=Path('/workspace')):
        raise ValueError('private storage required')
    rows=catalogue(base)
    meta=base/'joined_metadata.json'
    if a.read and not meta.exists():
        raise ValueError('freeze first')
    dump(meta,rows)
    print(len(rows),sha(meta.read_bytes()))
    if a.read:
        lock=Path(__file__).parent/'research/locks/joined.sha256'
        assert sha(meta.read_bytes())==lock.read_text().split()[0]
        fetch(base/'upstream.git',base,rows,'joined_')
    else:
        print('Uncached',sum(subprocess.run(['git','--git-dir='+str(base/'upstream.git'),
              'cat-file','-e',row['git_blob']],env=dict(os.environ,GIT_NO_LAZY_FETCH='1'),
              stderr=subprocess.DEVNULL).returncode!=0 for row in rows))
