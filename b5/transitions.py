"""Explicit, non-learned evidence domains. Never infer a service or a judicial deadline."""
from datetime import date
import re
from policy import plan
from run import dates, calendar_shift
from restore import recover, project
from field_legacy import filter_numbers

REVISED=('revised','without_date_fix','without_number_fix')

def recover_numbers(t,b,di,si,text,hold):
    if t.mode not in REVISED or t.mode=='without_number_fix' or project(text)[0]==project(text)[1]:
        raise hold('missing_docket')
    t.events[si]['issue']='no_usable_number'
    t.gaps=['提取文书案号']
    t.select('提取文书案号',['scan','hold'],{'original_scan':'unchanged text already used'})
    retry=[]
    def invoke(op,p):
        i=t.step(op,p,[(di,['text'],'text','restore.project short Chinese parentheses'),
                       (si,[],'retry','no usable number')],lambda:b.call(op,**p))
        retry.append(i)
        return t.get(i)
    values,proof=recover(text,invoke)
    if not values:
        raise hold('unresolved_docket')
    k=t.step('restore',{'scan':t.get(retry[0]),'source_sha':t.get(di)['source_sha']},
             [(di,['text'],'text','reverse unique normalized span'),(retry[0],[],'scan','identity')],
             lambda:proof['restored'])
    return filter_numbers([row['original'] for row in t.get(k)]),k

def repair_dates(t,qi,i):
    text=t.get(qi)
    # Only remove internal whitespace in a complete date. Never join arbitrary digit runs.
    spans=list(re.finditer(r'(?<!\d)(?:19|20)\d{2}\s*年\s*\d{1,2}\s*月\s*\d{1,2}\s*日',text))
    changes=[(x.start(),x.end()) for x in spans if re.search(r'\s',x[0])]
    if t.mode not in REVISED or t.mode=='without_date_fix' or not changes:
        return i
    t.events[i]['issue']='split_date_tokens'
    t.select('缺少日期',['date','hold'],{'original_dates':'already read'})
    for start,end in reversed(changes):
        text=text[:start]+re.sub(r'\s','',text[start:end])+text[end:]
    return t.step('dates',dict(text=text,original_spans=changes),
                  [(qi,[],'text','remove whitespace inside dated spans'),
                   (i,[],'retry','incomplete dates')],lambda:[v.isoformat() for v in dates(text)])

def header(text):
    if text.count('<!-- INFO END -->')!=1:
        return []
    values=[]
    for n,line in enumerate(text.split('<!-- INFO END -->')[0].splitlines()):
        plain=re.sub(r'\s','',line)
        hits=re.findall(r'(?<!\d)(\d{4})年(\d{1,2})月(\d{1,2})日',plain)
        if hits and re.search(r'修正|修订|修改|废止|版本',plain):
            return []
        for role in ('公布','施行'):
            if role in plain:
                if len(hits)!=1:
                    return []
                values.append(dict(source_line=n,text=line.strip(),role=role,iso=date(*map(int,hits[0])).isoformat()))
    return values

def collect_header(t,di,p,deps,proof,hold):
    # Header grammar supplies observed date candidates; no filename date enters a tool.
    m=t.step('header',dict(text=t.get(di)['text']),[(di,['text'],'text','identity')],
             lambda:header(t.get(di)['text']))
    observed=t.get(m)
    if len(observed)!=2 or len({x['source_line'] for x in observed})!=2 or len({x['role'] for x in observed})!=2:
        raise hold('date_evidence_ambiguous')
    order=[next(i for i,r in enumerate(observed) if r['role']==name) for name in ('公布','施行')]
    a,z=[observed[i] for i in order]
    p.update(quote=a['text'],result=z['text'],heading='公布记录')
    proof.extend([p['quote'],p['result']])
    deps.extend([(m,[order[0],'text'],'quote','identity'),(m,[order[1],'text'],'result','identity')])
    return m,order

def duration(t,b,m,order,p,deps,hold):
    observed=t.get(m)
    method=t.select('时间跨度',['date','execution','notice'])
    if method!='date':
        raise hold('wrong_calculator_signature')
    labels=['起始时间','结束时间']
    d=plan(t.key,['开始日期','截止日期'],labels)
    t.menu.append(dict(options=labels,allocation=d,others='lower_assignment_or_tie'))
    positions=[order[labels.index(x['action'])] for x in d['plans'][0]['pairs']]
    args={k:observed[i]['iso'] for k,i in zip(('start_date','end_date'),positions)}
    if args['start_date']>args['end_date']:
        raise hold('date_order')
    op='difference' if t.mode=='alternative' else 'date'
    c=t.step(op,args,[(m,[v,'iso'],k,'date role allocation') for k,v in zip(args,positions)],
             lambda:b.call(op,**args))
    days=t.get(c) if op=='date' else t.get(c)['days']
    if type(days)!=int or days<0:
        raise hold('bad_duration')
    p['dates']=dict(**args,days=days)
    deps.append((c,[],'dates.days','calendar day difference'))
    return c

def anniversary(t,m,order,p,deps):
    a=t.get(m)[order[0]]
    shift=dict(start=a['iso'],count=1,unit='years')
    y=t.step('calendar_shift',shift,[(m,[order[0],'iso'],'start','identity')],
             lambda:calendar_shift(date.fromisoformat(shift['start']),1,'years').isoformat())
    p['anniversary']=t.get(y)
    deps.append((y,[],'anniversary','identity'))
    return y

def period(t,b,di,p,deps,proof,hold):
    m,order=collect_header(t,di,p,deps,proof,hold)
    t.gaps=['时间跨度','公布日周年']
    duration(t,b,m,order,p,deps,hold)
    t.gaps=['公布日周年']
    anniversary(t,m,order,p,deps)
