"""Separate process. Check raw receipts and products before publishing any counts."""
from pathlib import Path
from hashlib import sha256
import argparse, json, os, subprocess, time
from collections import Counter
from audit import check, lawcheck, hcheck, period, fee, joint, role, inventory

def encode(x):
    return json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(',',':'))

def sha(data):
    return sha256(data).hexdigest()

def digest(x):
    return sha(encode(x).encode())

def require(v, reason):
    if not v:
        raise ValueError(reason)

def audit(row,folder,work,proc):
    require(not row['human_confirmed'] and row['permissions']==['local_read','unsigned_draft'],'permissions')
    seen=set()
    events=row['events']
    require(row['budget']==18 and len(events)<=18,'budget')
    for i,e in enumerate(events):
        op,a,r=e['op'],e['args'],e['receipt']
        require(e['id']==i and e['remaining']==17-i,'order')
        require(e['sha']==digest(r) and e['args_sha']==digest([op,a]),'hash')
        require(e['args_sha'] not in seen,'duplicate')
        seen.add(e['args_sha'])
        for src in e['from']:
            require(0<=src['event']<i,'future')
            value=events[src['event']]['receipt']
            for k in src['path']:
                value=value[k]
            require(digest(value)==src['sha'],'parent_sha')
            if src['via']=='identity' and src['arg'] in a:
                require(value==a[src['arg']],'binding')
        if op in ('vector','overlap','bm25'):
            if row['job']['kind']=='joint' and a['query']!=row['job']['title']:
                require(len(e['from'])==1 and e['from'][0]['arg']=='query' and
                        e['from'][0]['via']=='identity' and e['from'][0]['path'][-1]=='title' and
                        a['query']==joint.resolve(row['job'],work)['title'],'derived_query')
            else:
                require(a['query']==row['job']['title'],'query')
        else:
            require(bool(e['from']),'missing_parent')
        if op=='brief':
            require(F(folder/'candidate.docx')==r['sha256'],'draft_hash')
            require(Path(r['path']).resolve()==(folder/'candidate.docx').resolve(),'draft_path')
        if op=='readback':
            require(a==events[i-1]['receipt'] and events[i-1]['op']=='brief','file_binding')
        if op=='verify':
            require(a['page']==next(p['receipt'] for p in events[:i] if p['op']=='pdf'),'page_binding')
        if op in ('date','difference') and row['job']['kind'] in ('period','joint'):
            fields=events[e['from'][0]['event']]['receipt']
            require({z['role']:z['iso'] for z in fields}=={'公布':a['start_date'],'施行':a['end_date']},'role_binding')
        elif op=='date':
            require([a['start_date'],a['end_date']]==events[i-1]['receipt'],'date_binding')
        if op=='execution' and row['job']['kind']=='role':
            src,=e['from']
            require(events[src['event']]['op']=='currency' and src['arg']=='amount_yuan','role_binding')
        elif op=='execution':
            require(events[i-1]['op']=='money' and {z[1] for z in events[i-1]['receipt']}=={a['amount_yuan']},'amount_binding')
        if op=='read':
            require(a['url']==events[i-1]['receipt'][0]['url']==r['url'],'search_binding')
        if op in ('currency','passages','vector','overlap','bm25','references','ordinal','scan','date','difference','execution','verify','check','readback'):
            proc.stdin.write(encode(dict(op=op,p=a))+'\n')
            proc.stdin.flush()
            replay=json.loads(proc.stdout.readline())
            require('result' in replay and replay['result']==r,'replay_'+op)
    if row['status']!='draft':
        require(not (folder/'product.json').exists() and not row['product_sha'],'unsafe_artifact')
        return
    p=json.loads((folder/'product.json').read_bytes())
    require(digest(p)==row['product_sha'] and p==events[-3]['args'],'product_binding')
    require(not row['invalid'] and not row['remaining'],'open_dependency')
    require([e['op'] for e in events[-4:]]==['check','brief','readback','check'],'closing')
    for i in (-4,-1):
        r=events[i]['receipt']
        require(r['counts']['pass']==r['total']>0,'quotes')
    if row['job']['kind'] in ('cite','law','joint'):
        checks=[e for e in events if e['op']=='verify']
        require(checks and checks[-1]['receipt']['status']=='ok','missing_check')
        require(checks[-1]['receipt']['articles'][0]['index']==p['citation']['index'],'ordinal')
    if row['job']['kind'] in ('period','joint'):
        require(any(e['op']=='calendar_shift' and e['receipt']==p['anniversary'] for e in events),'anniversary')
        require(any((e['op']=='date' and e['receipt']==p['dates']['days']) or (e['op']=='difference' and e['receipt']['days']==p['dates']['days']) for e in events),'period')
    if row['job']['kind'] in ('inventory','role'):
        loc,=[e for e in events if e['op']=='money_spans']
        spans=loc['receipt']['rows']
        cells=[e for e in events if e['op']=='currency']
        require(1<=len(cells)<=2 and len(cells[0]['receipt'])==len(spans),'incomplete_conversion')
        values=cells[0]['receipt'].copy()
        bad=[k for k,x in enumerate(values) if not x['accepted']]
        if bad:
            require(len(cells)==2,'rejected_input')
            for k,x in zip(bad,cells[1]['receipt'],strict=True):
                values[k]=x
        for span,x,item in zip(spans,values,p['items'],strict=True):
            require(loc['args']['text'][span['start']:span['end']]==span['raw'],'span')
            require(x['accepted'] and item==dict(**span,yuan=x['yuan'],cents=x['cents']),'conversion_binding')
    if row['job']['kind'] in ('fee','role'):
        require(any(e['op']=='execution' and e['args']=={'amount_yuan':p['fee']['amount_yuan']} and
                    e['receipt']['total_yuan']==p['fee']['total_yuan'] for e in events),'fee_binding')
    if row['job']['kind']=='date':
        require(any(e['op']=='date' and e['receipt']==p['dates']['days'] for e in events),'days')

def F(path):
    return sha(path.read_bytes())

def run(work,out,report):
    start=time.monotonic()
    jobs=json.loads((work/'jobs.local.json').read_bytes())
    cost=json.loads((out/'cost.json').read_bytes())
    require(len(jobs)==cost['jobs'],'incomplete_run')
    results=[]
    proc=subprocess.Popen(['node','--permission','--allow-fs-read='+str(work),'--allow-fs-read='+str(out),
                           'ports.mjs'],cwd=work,stdin=-1,stdout=-1,text=True)
    try:
        with (out/'trace.jsonl').open() as lines:
            for i,(line,job) in enumerate(zip(lines,jobs,strict=True)):
                row=json.loads(line)
                folder=out/str(i)
                require(job=={k:row['job'][k] for k in job} and row['mode']==cost['mode'],'job')
                mod={'law':lawcheck,'review':hcheck,'period':period,'fee':fee,'joint':joint,'role':role,'inventory':inventory}.get(job['kind'],check)
                support=mod.check_source(job,work)
                try:
                    audit(row,folder,work,proc)
                    verdict='stop'
                    if row['status']=='draft':
                        verdict=mod.check(job,json.loads((folder/'product.json').read_bytes()),
                                          folder/'candidate.docx',work)
                except (KeyError,ValueError,IndexError,StopIteration,TypeError) as exc:
                    verdict='audit_error:'+str(exc)[:60]
                steps=row['events']
                flags=[(e['id'],e['issue']) for e in steps if e.get('issue')]
                results.append(dict(id=i,kind=job['kind'],mode=row['mode'],goal_sha=digest(row['job']),
                      verdict=verdict,status=row['status'],source=support,flags=flags,
                      steps=[e['op'] for e in steps],artifact=row['product_sha'],
                      docx_sha=F(folder/'candidate.docx') if (folder/'candidate.docx').exists() else None,
                      bytes_read=sum(len(e['receipt'].get('text','').encode()) for e in steps if e['op']=='read'),
                      elapsed_ns=row['ns'],trace_sha=sha(line.encode())))
    finally:
        proc.stdin.close()
        proc.wait()
    require(proc.returncode==0,'bridge_exit')
    summary=dict(cost=cost,audit_s=time.monotonic()-start,trace_sha=F(out/'trace.jsonl'),
                 results=results)
    report.write_text(encode(summary)+'\n')
    print(row['mode'],dict(Counter((r['kind'],r['verdict'],r['status']) for r in results)))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('report',type=Path)
    args=p.parse_args()
    if args.report.exists():
        raise SystemExit('choose a fresh report path')
    run(args.work.resolve(),args.out.resolve(),args.report)
