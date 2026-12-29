"""Inventory only by default. Fetch the frozen independent time cohort explicitly."""
from pathlib import Path
from urllib.parse import quote
import argparse, os, re
from obtain import git, REV, REMOTE, dump, fetch, sha

TAGS = ['在线诉讼规则','在线调解规则','互联网法院案件管辖','使用人脸识别技术',
        '审理劳动争议','审理垄断民事','建设工程施工合同','海洋生态环境损害',
        '涉外民商事案件适用国际条约','审理涉彩礼','审理网络消费','审理银行卡',
        '审理预付式消费','审理食品药品惩罚性赔偿']
def catalogue(base):
    cache=base/'upstream.git'
    assert git(cache,'remote','get-url','origin').decode().strip()==REMOTE+'.git'
    assert git(cache,'rev-parse','HEAD').decode().strip()==REV
    items=git(cache,'ls-tree','-rz',REV,'--','司法解释/').decode().split('\0')
    out=[]
    for item in items:
        if not item:
            continue
        meta,path=item.split('\t')
        tag=next((t for t in TAGS if t in path),None)
        if tag and re.search(r'\(202[1-6]-\d\d-\d\d\)\.md$',path):
            mode,kind,blob=meta.split()
            assert mode=='100644' and kind=='blob'
            out.append(dict(title=Path(path).stem.rsplit('(',1)[0],path=path,git_blob=blob,
                            url=f'{REMOTE}/blob/{REV}/{quote(path)}',family=tag))
    assert len(out)==len(set(x['family'] for x in out))==len(TAGS)
    return out

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('base',type=Path)
    parser.add_argument('--read',action='store_true')
    a=parser.parse_args()
    os.umask(0o077)
    base=a.base.resolve()
    if any((d/'.git').exists() for d in [base,*base.parents] if str(d) not in ('/workspace','/tmp')):
        raise ValueError('private storage required')
    rows=catalogue(base)
    meta=base/'period_metadata.json'
    if a.read and not meta.is_file():
        raise ValueError('freeze first')
    dump(meta,rows)
    print(len(rows),sha(meta.read_bytes()))
    if a.read:
        lock=Path(__file__).parent/'research/locks/period.sha256'
        assert sha(meta.read_bytes())==lock.read_text().split()[0]
        fetch(base/'upstream.git',base,rows,'period_')
