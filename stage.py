"""Construct the input boundary exclusively from inventories and source hashes."""
import sys
from pathlib import Path
from hashlib import sha256
import json
import shutil

def h(x):
    return sha256(x).hexdigest()

def stage(work, base, group):
    index=work/'index.json'
    if h(index.read_bytes())!='0c08029470aec7156f6fbaf6f60e2058ba2c00c062ca932bd19eac0d2353f9ce':
        raise ValueError('use a fresh prepared runtime')
    rows=json.loads(index.read_bytes())
    old=[]
    for row in rows:
        p=work/'data/cases'/(h(row['url'].encode())[:16]+'.html')
        if p.exists():
            row['sha256']=h(p.read_bytes())
            old.append(row)
    if len(old)!=146:
        raise ValueError('archive input drift')
    jobs=[]
    if group=='T':
        jobs=[dict(title=r['title'],kind='cite') for r in old]
    elif group=='M':
        jobs=[dict(title=r['title'],kind='fee') for r in old]
    elif group=='R':
        for row in old:
            for kind in ('date','cite'):
                jobs.append(dict(title=row['title'],kind=kind))
    elif group in ('G','H','I','P'):
        prefix={'G':'','H':'case_','I':'period_','P':'joined_'}[group]
        meta=(base/(prefix+'metadata.json')).read_bytes()
        lock={'P':'joined.sha256','I':'period.sha256'}.get(group,'catalog.sha256')
        expected=dict(line.strip().split()[::-1] for line in
                      (Path(__file__).parent/'research/locks'/lock).read_text().splitlines())
        if h(meta)!=expected['../b5-sources/'+prefix+'metadata.json']:
            raise ValueError('unfrozen catalogue')
        new=json.loads(meta)
        folder=work/'data/statutes'
        folder.mkdir()
        rows=[r for r in rows if r['title'] not in {n['title'] for n in new}]
        for row in new:
            name=h(row['url'].encode())[:16]+'.txt'
            shutil.copyfile(base/'text'/name,folder/name)
            rows.append(row)
            if group=='P':
                topic=row['title'].removeprefix('最高人民法院关于审理').split('案件')[0]
                jobs.append(dict(title=topic,kind='joint'))
                continue
            jobs.append(dict(title=row['title'],kind={'G':'law','H':'review','I':'period'}[group]))
    else:
        raise ValueError(group)
    index.write_text(json.dumps(rows,ensure_ascii=False))
    (work/'jobs.local.json').write_text(json.dumps(jobs,ensure_ascii=False))
    print('staged',group,len(jobs),'jobs,',len(rows),'catalogue entries')

if __name__=='__main__':
    stage(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3])
