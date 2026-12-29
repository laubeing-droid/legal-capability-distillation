"""Arithmetic from an expressly hypothetical, single material amount."""
import re
import unicodedata
from run import amounts

def domain(text, found, localized=False):
    # Cover every currency marker and require a unique positive face value.
    if not found or len(found)!=text.count('元') or len({v for _,v in found})!=1:
        return False
    s=''.join(unicodedata.normalize('NFKC',text).split())
    if re.search(r'美元|日元|欧元|港币|台币|英镑|澳币|美金|外币|韩币|[€$£]|USD|HKD|EUR|JPY|GBP|圆',s,re.I):
        return False
    window=s
    if localized:
        window='。'.join(re.findall(r'[^。；！？]{0,42}元.{0,6}',s))
    if re.search(r'([\d万亿][或、至到~—–－-]|[±负+~—–－-]|约|余|近|逾|超|不足|以上|以下|不满|[不少低高多]于|至少|至多|左右)(?:人民币|¥)?[\d.]|元(?:以上|以下|以内|起算|左右|上下|余|多|至\d|到\d|[-~—–]|[\d零一二三四五六七八九十]+[角分])',window):
        return False
    for raw,_ in found:
        if not re.fullmatch(r'(?:[1-9]\d*|[1-9]\d{0,2}(?:,\d{3})+)(?:\.\d{1,2})?万?元',raw):
            return False
    return True

def estimate(t,b,qi,p,deps,proof,hold):
    text=t.get(qi)
    t.gaps=['执行标的金额','执行申请费用试算']
    op=t.select(t.gaps[0],['scan','money','references'])
    if op!='money':
        raise hold('wrong_reader')
    mi=t.step(op,dict(text=text),[(qi,[],'text','identity')],lambda:amounts(text))
    result=t.get(mi)
    joined=t.mode in ('fee_fix','join_only')
    local=t.mode in ('fee_fix','local_only')
    if not domain(text,result) and (local or joined):
        t.events[mi]['issue']='amount_guard'
    original=None
    if joined and not result:
        # Keep punctuation and digit runs separate. Only close a gap before the unit.
        spans=list(re.finditer(r'(?<![0-9.,，])([1-9][0-9]*(?:\.[0-9]{1,2})?)\s+(万?元)',text))
        if spans and len(spans)==text.count('元'):
            t.select('人民币金额',['money','hold'],{'original':'empty'})
            compact=text
            for m in reversed(spans):
                compact=compact[:m.start()]+m[1]+m[2]+compact[m.end():]
            mi=t.step('money',dict(text=compact,spans=[m.span() for m in spans]),
                      [(qi,[],'text','remove whitespace before unit only'),(mi,[],'retry','no amount')],
                      lambda:amounts(compact))
            result=t.get(mi)
            if [x[0] for x in result]!=[m[1]+m[2] for m in spans]:
                raise hold('amount_alignment')
            original=spans[0][0]
    if not domain(text,result,local):
        raise hold('no_single_amount')
    raw,value=result[0]
    t.gaps=['执行申请费用试算']
    op=t.select(t.gaps[0],['execution','notice','date'])
    if op!='execution' or t.mode=='no_calculator':
        raise hold('calculation_unavailable')
    k=t.step(op,dict(amount_yuan=value),[(mi,[0,1],'amount_yuan','identity')],
             lambda:b.call(op,amount_yuan=value))
    r=t.get(k)
    if r.get('source_key')!='court_fee' or not re.fullmatch(r'\d+\.\d{2}',r['total_yuan']):
        raise hold('unconfirmed_price')
    p['fee']=dict(raw=original or raw,amount_yuan=value,total_yuan=r['total_yuan'])
    deps.extend([(qi,[],'fee.raw','reversible original span') if original else (mi,[0,0],'fee.raw','identity'),(mi,[0,1],'fee.amount_yuan','identity'),
                 (k,['total_yuan'],'fee.total_yuan','identity')])
    proof.append(original or raw)
