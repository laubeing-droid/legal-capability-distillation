"""Private export from a fresh review.py suite. Never store this output in Git."""
import argparse, gzip, html, json, os
from collections import Counter
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
from io import BytesIO
from docx import Document
from review import MODES

ROOT=Path(__file__).resolve().parent
ARCHIVE=ROOT/'research'/'receipts'
SETS={'P':('06/P','简称联合核对'),'G':('04/G','民法典引条'),'I':('05/I','公布与施行'),
      'H':('04/H','案例核对'),'M':('06/repaired','执行申请费试算'),'R':('05/R','归档案例回归')}
def sha(b):
    return sha256(b).hexdigest()

def encode(x):
    return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()

def expected(part,mode):
    folder=ARCHIVE/part
    f=folder/'attempts.jsonl'
    with (f.open('rb') if f.exists() else gzip.open(str(f)+'.gz')) as stream:
        return [r for r in map(json.loads,stream) if r['mode']==mode]

def require(ok,reason):
    if not ok:
        raise ValueError(reason)

def event(e):
    """Include operative values and field paths, omit bulk source and retrieval text."""
    op,a,r=e['op'],e['args'],e['receipt']
    v={k:e[k] for k in ('id','op','args_sha','sha','from','remaining','ns','gaps','menu')}
    if 'issue' in e:
        v['issue']=e['issue']
    if op in ('date','difference','calendar_shift','execution','ordinal','pdf','verify','quote'):
        v.update(args=a,receipt=r)
    elif op in ('overlap','vector','bm25'):
        v.update(args=a,receipt=r)
    elif op=='read':
        v.update(args=a,source_sha=r['source_sha'])
    elif op=='references':
        v['counts']={k:len(vv) for k,vv in r.items() if isinstance(vv,list)}
        if len(a['text'])<100:
            v['projected']=a['text']
    elif op in ('scan','dates','money','header','restore'):
        v.update(receipt=r)
    elif op=='check':
        v.update(counts=r['counts'])
    elif op=='brief':
        v['docx_sha']=r['sha256']
    return v

def build(base,dest):
    root=dest.resolve()
    if any((p/'.git').exists() for p in [root,*root.parents] if p!=Path('/workspace')):
        raise ValueError('private directory only')
    root.mkdir(mode=0o700,parents=True)
    files={}
    totals=Counter()
    journal=[]
    stats={}
    page=['''<!doctype html><html lang="zh-CN"><meta charset="utf-8"><meta name="viewport" content="width=device-width">
<meta http-equiv="Content-Security-Policy" content="default-src 'none';style-src 'unsafe-inline'">
<title>法律资料核对稿 · B5</title>
<style>body{max-width:58rem;margin:3rem auto;padding:0 1.5rem;color:#172b35;font:17px/1.7 sans-serif}
h2{border-top:2px solid #276557;padding-top:1rem;margin-top:2.5rem}a{color:#18584a}small{color:#566;}
li{margin:.7em 0}nav a{margin-right:1.2rem}small{display:block}</style>
<h1>法律资料核对稿 · B5</h1><p>内部研究件，未签发。先解压再打开本页。下列稿件只通过限定范围的机械复核，须由律师确认官方来源、时点、适用条件与事实。不得据此公开、训练或直接执业。</p>
<p>前四组是第三方转录材料。M、R 是已揭盲的同批归档材料，按业务分别列出。编号从 0 开始，与轨迹对应。每份文档配有结构化结果，停止或拒绝见 decisions.jsonl。</p>''']
    page.append('<nav>'+''.join(f'<a href="#{g}">{g} {name}</a>' for g,(_,name) in SETS.items())+'</nav>')
    for g,(part,label) in SETS.items():
        mode=MODES[g]
        folder=base/g
        source=folder/mode
        report=json.loads((folder/(mode+'.json')).read_bytes())
        lines=(source/'trace.jsonl').read_bytes()
        require(sha(lines)==report['trace_sha'],'trace file')
        old=expected(part,mode)
        count=Counter()
        entries=[]
        for prev,r,line in zip(old,report['results'],lines.splitlines(keepends=True),strict=True):
            ident=r['id']
            check=('id','goal_sha','kind','status','verdict','source','artifact','docx_sha')
            require(all(prev[k]==r[k] for k in check),f'outcome drift {g}-{ident}')
            require(sha(line)==r['trace_sha'],'trace')
            raw=json.loads(line)
            require(sha(encode(raw['job']))==r['goal_sha'],'goal')
            count[r['verdict']]+=1
            totals['attempts']+=1
            receipt=dict(group=g,job=raw['job'],events=[event(e) for e in raw['events']],review=r)
            journal.append(encode(receipt)+b'\n')
            if r['verdict']!='pass':
                continue
            product=(source/str(ident)/'product.json').read_bytes()
            doc=(folder/'review'/f"{r['kind']}-{ident}.docx").read_bytes()
            require(sha(product)==r['artifact'] and sha(doc)==r['docx_sha'],'product hash')
            p=json.loads(product)
            require('未签发' in '\n'.join(q.text for q in Document(BytesIO(doc)).paragraphs),'unsigned')
            stem=f"{g}/{ident:03d}-{r['kind']}"
            files[stem+'.docx']=doc
            files[stem+'.json']=product
            details=[]
            if 'dates' in p:
                x=p['dates']
                details.append(f"{x['start_date']} 至 {x['end_date']}，{x['days']} 天")
            if 'citation' in p:
                x=p['citation']
                details.append(f"民法典第 {x['index']} 条，PDF 第 {x['page']} 页")
            if 'fee' in p:
                x=p['fee']
                details.append(f"假设标的 {x['amount_yuan']} 元，试算 {x['total_yuan']} 元")
            entries.append(f'<li><a href="{stem}.docx">{g}{ident:03d}　{html.escape(p["title"])}</a> · <a href="{stem}.json">数据</a><small>{"　".join(details)}</small></li>')
            totals['passed']+=1
        page.append(f'<h2 id="{g}">{g}　{label}　{len(entries)} / {len(old)}</h2><ul>'+''.join(entries)+'</ul>')
        stats[g]=dict(counts=count,trace=report['trace_sha'],cost=report['cost'],audit_s=report['audit_s'],
                      docx_matches=count['pass'],all_outcomes_equal=len(old))
    files['index.html']=('\n'.join(page)+'</html>').encode()
    files['decisions.jsonl']=b''.join(journal)
    files['README.txt']=('仅供业主私下复核。解压后打开 index.html。decisions.jsonl 含全部主条件通过、拒绝、停机，'
        '省略大段源文和全文回读，保留参数与回执哈希、实参来源、关键计算和实际重试。'
        '完整回执在每组执行目录的 trace.jsonl。第三方转录未经官网逐字校核，不作训练或对外再分发。'
        '试算不确定执行标的，日差不认定期限，民法典只定位条首。').encode()
    files['SHA256SUMS']=''.join(f'{sha(v)}  {n}\n' for n,v in sorted(files.items())).encode()
    path=root/'B5-review.zip'
    with ZipFile(path,'x') as z:
        for n,data in sorted(files.items()):
            z.writestr(ZipInfo(n),data,compress_type=ZIP_DEFLATED)
    with ZipFile(path) as z:
        require(z.testzip() is None and set(z.namelist())==set(files),'zip CRC')
        for n,v in files.items():
            require(z.read(n)==v,n)
    return dict(summary=stats,totals=totals,zip_sha256=sha(path.read_bytes()),size=path.stat().st_size)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('base',type=Path)
    parser.add_argument('dest',type=Path)
    args=parser.parse_args()
    os.umask(0o077)
    print(json.dumps(build(args.base,args.dest),indent=2))
