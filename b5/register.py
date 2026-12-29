"""Money evidence from a live passage, without asserting an obligation."""
from decimal import Decimal
import re,unicodedata
import yaml
from run import LABELS
from open_headings import collect,BOUNDED

def compact(s):
    return ''.join(unicodedata.normalize('NFKC',s).split())

def sections(text,row,hold):
    front,sep,rest=text.partition('\n---')
    if not sep or not front.startswith('---'):
        raise hold('no_metadata')
    data=yaml.safe_load(front[3:])
    if not isinstance(data,dict) or data.get('source_url')!=row['official']:
        raise hold('unmatched_url')
    if compact(row['title']) not in compact(data['title']) or str(row['no'])!=str(data['case_number']):
        raise hold('unmatched_identity')
    found={}
    active=None
    for line in rest.splitlines():
        head=compact(line.strip().strip('*# ')).strip('【】:。[]')
        if head in LABELS:
            if head in found:
                raise hold('non_unique_heading')
            active=head
            found[head]=[]
        elif line.startswith('#'):
            active=None
        elif active and line.strip():
            found[active].append(line.strip())
    return {label:'\n'.join(lines) for label,lines in found.items() if lines}

NUMBER=re.compile(r'(?<![0-9.])(?:[0-9]{1,3}(?:[,，][0-9]{3})+|[0-9]+)(?:\.[0-9]+)?\s*[万亿]?\s*元')
CURRENCY=re.compile(r'美元|欧元|美金|日元|港元|港币|澳元|英镑|新加坡元|外币|JPY|USD|EUR|HKD|[€$£]',re.I)

def spans(text):
    folded=text.translate(str.maketrans('０１２３４５６７８９．','0123456789.'))
    if CURRENCY.search(folded):
        return dict(issue='foreign_currency')
    rows=[]
    for m in NUMBER.finditer(folded):
        before=folded[max(0,m.start()-8):m.start()].rstrip()
        after=folded[m.end():m.end()+10].lstrip()
        if re.search(r'[一二三四五六七八九十百千万亿负\-−±]$|[0-9][,.]$',before) or re.match(r'[0-9零一二三四五六七八九十]+[角分]',after):
            return dict(issue='mixed_units')
        rows.append(dict(raw=text[m.start():m.end()],start=m.start(),end=m.end()))
    return dict(rows=rows)

def decimal_form(token):
    label=compact(token).replace(',','')
    m=re.fullmatch(r'([0-9]+(?:\.[0-9]+)?)([万亿]?)元',label)
    if not m or len(m[1])>18:
        return None
    n=Decimal(m[1])*{'':1,'万':10000,'亿':100000000}[m[2]]
    return format(n,'.2f') if n*100==int(n*100) else None

def convert(t,b,mi,hold):
    matches=t.get(mi)
    if matches.get('issue'):
        raise hold(matches['issue'])
    rows=matches['rows']
    if not rows:
        raise hold('missing_amount')
    raw=[z['raw'] for z in rows]
    converted=[decimal_form(x) for x in raw]
    if None in converted:
        raise hold('subcent_or_excess_length')
    direct=t.mode in ('normalize_first','bounded_direct')
    vals=converted if direct else raw
    ci=t.step('currency',dict(values=vals),
              [(mi,['rows',i,'raw'],f'values.{i}','convert unit' if direct else 'identity') for i in range(len(rows))],
              lambda:b.call('currency',values=vals))
    outputs=[(ci,i) for i in range(len(rows))]
    bad=[i for i,r in enumerate(t.get(ci)) if not r['accepted']]
    if bad:
        t.events[ci]['issue']='rejected_currency_syntax'
        if direct or t.mode in ('no_repair','fixed','bounded_no_repair'):
            raise hold('repair_disabled')
        t.gaps=['人民币金额']
        t.select('人民币金额',['money','hold'],{'currency':'raw form rejected'})
        retry=[converted[j] for j in bad]
        ni=t.step('currency',dict(values=retry),
                  [(mi,['rows',j,'raw'],f'values.{k}','exact scale to yuan') for k,j in enumerate(bad)]
                  +[(ci,[j,'accepted'],'retry','only rejected literals') for j in bad],
                  lambda:b.call('currency',values=retry))
        for k,j in enumerate(bad):
            outputs[j]=(ni,k)
    items=[]
    for i,(e,k) in enumerate(outputs):
        response=t.get(e)[k]
        if not response['accepted'] or response['yuan']!=converted[i]:
            raise hold('bad_conversion')
        items.append(dict(**rows[i],yuan=response['yuan'],cents=response['cents']))
    return items,outputs

def pinpoint(t,b,qi,role,hold):
    text=t.get(qi)
    clauses=[s.strip() for s in re.split(r'(?<=[。；;！？])|(?<=，)(?![0-9]{3}(?:[,，]|元))',text) if s.strip()]
    clauses=[s for s in clauses if role in compact(s)]
    if not clauses:
        raise hold('unmatched_role')
    args=dict(keyword=role,caseSummary='',title='',caseDigest='',
              contentText='\n'.join(' '.join(s.splitlines()) for s in clauses),
              maxPassages=len(clauses),passageMaxChars=18000)
    i=t.step('passages',args,[(qi,[],'contentText','split at punctuation, keep requested role')],
             lambda:b.call('passages',**args))
    results=t.get(i)
    if not results or len(results)!=len(set(' '.join(s.splitlines()) for s in clauses)):
        raise hold('passage_coverage')
    bound=[]
    for j,passage in enumerate(results):
        segment=compact(passage)
        m=re.search(re.escape(role)+r'(?:为|共计|计|共|:|合计|款|人民币|损失|各|费){0,3}([0-9][0-9,.]*[万亿]?元)',segment)
        if not m:
            raise hold('uncertain_role')
        if (t.mode in BOUNDED or t.mode in ('scoped','inside_only')) and re.match(
                r'(?:\(|,|，)?(?:含|已含|内含|其中|包含|包括|共计|合计)',segment[m.end():]):
            raise hold('inclusive_amount')
        if t.mode in BOUNDED or t.mode in ('scoped','scope_only'):
            # Qualifiers belong to a numeric argument, never to a substring in a role.
            left=segment[:m.start()]
            bridge=segment[m.start()+len(role):m.start(1)]
            tail=segment[m.end():]
            if (re.search(r'与$|和$|、$|及$|以及$|约$|至少$|不超过$|共计$|合计$',left)
                or re.search(r'共计|合计|各',bridge) or re.match(r'以上|以下|左右|[余多至到]',tail)):
                raise hold('uncertain_role')
        elif re.search(r'合计|共计|及|以及|等费用|[至到约余多]|以上|以下',segment[max(0,m.start()-8):m.end()+2]):
            raise hold('uncertain_role')
        spans0=spans(passage).get('rows',[])
        if len(spans0)!=1 or compact(spans0[0]['raw'])!=m[1]:
            raise hold('uncertain_context')
        bound.append((j,decimal_form(m[1])))
    if len({v for _,v in bound})!=1:
        raise hold('multiple_role_values')
    return i,bound[0][0]

def register(t,b,di,p,deps,proof,hold):
    readings=collect(t,di,hold)
    name,qi=readings[0]
    text=t.get(qi)
    p.update(heading=name,quote=text)
    deps.append((qi,[],'quote','identity'))
    if t.job['kind']=='inventory':
        second,si=readings[1]
        p.update(points=t.get(si),points_heading=second,official=t.get(di)['official'])
        deps.extend([(si,[],'points','identity'),(di,['official'],'official','identity')])
        proof.append(p['points'])
        parent,path=qi,[]
    else:
        p['role']=t.job['role']
        i,j=pinpoint(t,b,qi,p['role'],hold)
        parent,path=i,[j]
        text=t.get(i)[j]
        p['passage']=text
        deps.append((i,[j],'passage','identity'))
    t.gaps=['人民币金额']
    if t.select('人民币金额',['scan','money','references','hold'])!='money':
        raise hold('wrong_reader')
    mi=t.step('money_spans',dict(text=text),[(parent,path,'text','identity')],lambda:spans(text))
    items,outputs=convert(t,b,mi,hold)
    p['items']=items
    for i,(e,j) in enumerate(outputs):
        deps.extend([(mi,['rows',i,'raw'],f'items.{i}.raw','identity'),
                     (e,[j,'yuan'],f'items.{i}.yuan','identity'),
                     (e,[j,'cents'],f'items.{i}.cents','identity')])
    if t.job['kind']=='role':
        if len(items)!=1:
            raise hold('ambiguous_obligation')
        t.gaps=['执行申请费用试算']
        if t.select(t.gaps[0],['execution','notice','date','hold'])!='execution':
            raise hold('wrong_calculator')
        e,j=outputs[0]
        x=items[0]
        k=t.step('execution',dict(amount_yuan=x['yuan']),[(e,[j,'yuan'],'amount_yuan','identity')],
                 lambda:b.call('execution',amount_yuan=x['yuan']))
        p['fee']=dict(raw=x['raw'],amount_yuan=x['yuan'],total_yuan=t.get(k)['total_yuan'])
        deps.append((k,['total_yuan'],'fee.total_yuan','identity'))
    proof.extend(r['raw'] for r in items)

def lines(p):
    for n,r in enumerate(p.get('items',[]),1):
        yield f"第{n}处｜原文 {r['raw']}｜{r['yuan']} 元｜{r['cents']} 分"
