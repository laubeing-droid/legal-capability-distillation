"""Prepare only data and business requests. Never open the independent score file."""
from pathlib import Path
from hashlib import sha256
import json,re,shutil,sys
from lxml import html
from stage import h
from obtain import put

FAMILIES={'执行','赔偿','劳动','借贷'}
CAT='b520a0618957c108a52a355e5f0d0518fea0c15664646d54f33760140c67f167'
OLD=[13,15,22,29,30,31,33,35,36,41,43,45,46,60,62,69,73,86,87,89,90,94,98,111,114,118,129,137]
ROLES='经济损失 精神损害抚慰金 本金 律师费 违约金 合理费用 受理费 医疗费 鉴定费 工资 货款 报酬 交通费 赔偿金 赔偿款 罚金 罚款 利息'.split()
QUESTIONS=[['请核对法院最终处理的结果','请摘录本案裁判的核心观点'],
           ['请按生效裁判的结论核对各笔给付款','请摘录法院的裁判主旨'],
           ['判决最后怎么处理','法院裁判的核心观点是什么']]

def cohort(base,group='U'):
    raw=(base/'metadata.json').read_bytes()
    if h(raw)!=CAT:
        raise ValueError('unlocked metadata')
    keep={'U':FAMILIES,'V':{'知识产权与竞争','商事','保险'}}[group]
    return [row for row in json.loads(raw) if row['family'] in keep]

def question(path):
    root=html.fromstring(path.read_text())
    text=[''.join(x.split()).strip('【】：:') for x in root.xpath('//div[contains(@class,"txt_txt")]//text()')]
    i=text.index('裁判结果')+1
    body=''.join(text[i:text.index('裁判理由',i) if '裁判理由' in text[i:] else len(text)])
    return min((s for s in ROLES if s in body),key=lambda s:(body.index(s),-len(s)),default='本金')

def stage(work,base,group):
    idx=work/'index.json'
    if h(idx.read_bytes())!='0c08029470aec7156f6fbaf6f60e2058ba2c00c062ca932bd19eac0d2353f9ce':
        raise ValueError('fresh B4 execution copy required')
    rows=json.loads(idx.read_bytes())
    jobs=[]
    if group in ('U','V'):
        records=cohort(base,group)
        if len(records)!={'U':39,'V':28}[group]:
            raise ValueError('cohort count')
        directory=work/'data/statutes'
        directory.mkdir()
        rows=[x for x in rows if x['url'] not in {r['official'] for r in records}]
        for row in records:
            name=h(row['url'].encode())[:16]+'.txt'
            shutil.copyfile(base/'text'/name,directory/name)
            rows.append({k:row[k] for k in ('title','no','git_blob','official','url')})
            jobs.append(dict(kind='inventory',title=row['title'],questions=QUESTIONS[0]))
    elif group=='N':
        old=[]
        for row in rows:
            p=work/'data/cases'/(h(row['url'].encode())[:16]+'.html')
            if p.exists():
                row['sha256']=h(p.read_bytes())
                old.append((row,p))
        if len(old)!=146:
            raise ValueError('archive count')
        for i in OLD:
            row,p=old[i]
            jobs.append(dict(kind='role',title=row['title'],role=question(p),questions=QUESTIONS[0][:1]))
    else:
        raise ValueError(group)
    idx.write_text(json.dumps(rows,ensure_ascii=False))
    put(work/'jobs.local.json',json.dumps(jobs,ensure_ascii=False).encode())
    print('staged',group,len(jobs))

if __name__=='__main__':
    if sys.argv[1]=='list':
        print(' '.join(str(r['no']) for r in cohort(Path(sys.argv[2]),*sys.argv[3:])))
    else:
        stage(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3])
