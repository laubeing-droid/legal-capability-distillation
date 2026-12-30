"""Read annotations only after every required run has finished. No fitting."""
from collections import Counter
from pathlib import Path
import gzip,json,sys
from predict import R4,ORDER,BLIND,LOCK,OLD,read,asset
from evaluate import triples,char_set,detail,count,ratio,TYPES
from teacher import load,sha,save,require
import numpy as np

GOLD={'dev':'84ef7ee79287231610335acd434a450f3eea639c910d4c65e629e4229844d261',
      'blind':'8ba48c93b2c1e941c388d5fb36881082c3ddf192783dc31bd644b1220d6a5937'}


def check(root,base,stage,run,arms,strict=False):
    src=base/stage/'inputs.jsonl'
    require(sha(src)==LOCK[stage],'input')
    docs=read(src)
    ids=[d['id'] for d in docs]
    require(len(ids)==len(set(ids)),'duplicate')
    traces={}
    costs={}
    for arm in arms:
        p=base/run/arm
        path,tau=asset(root,base,arm)
        c=load(p/'cost.json')
        require(c['name']==arm and c['stage']==stage and c['inputs']==LOCK[stage] and
                c['sha']==(sha(path) if path else None) and c['tau']==tau and c['strict']==strict and
                c['raw']==sha(p/'raw.npz') and c['trace']==sha(p/'trace.jsonl'),'asset or output')
        rows=read(p/'trace.jsonl')
        require([r['id'] for r in rows]==ids and c['docs']==len(ids),'IDs')
        require(all(r['mode']=='alias' and r['strictReview']==strict for r in rows),'mode')
        if path:
            with np.load(p/'raw.npz',allow_pickle=False) as z:
                for tag in ['direct','pipeline']:
                    require(z[tag].shape==(sum(z[tag+'_sizes']),7) and np.isfinite(z[tag]).all(),'scores')
                require([len(r['direct']['selected']) for r in rows]==z['direct_sizes'].tolist(),'tokens')
        traces[arm]=rows
        costs[arm]=c
    target=base/stage/'holdout.jsonl'
    require(sha(target)==GOLD[stage],'holdout')
    truth=read(target)
    require([dict(id=d['id'],text=d['text']) for d in truth]==docs,'alignment')
    return truth,traces,costs


def rule_label(kind):
    if kind in ('name','org_rep','court_actor'):
        return 'PER'
    if kind.startswith('org_'):
        return 'ORG'
    if kind=='address_label':
        return 'address'


def canon(t,d):
    text=d['text']
    n=len(text)
    g=triples(d,n)
    if not t['projected']:
        host=direct=raw={(r['start'],r['end'],rule_label(r['type'])) for r in t['actions'] if rule_label(r['type'])}
    else:
        host=triples(t['projected'],n)
        direct=triples(t['direct'],n)
        raw=triples({'entities':t['direct']['original']},n)
    target={(r['start'],r['end'],r['label']) for r in d['entities'] if r['action']=='mask'}
    require(all(0<=a<b<=n for a,b in t['masked']),'mask range')
    covered={i for a,b in t['masked'] for i in range(a,b)}
    mask=char_set(target)
    gaps={i for i,s in enumerate(text) if s in '\r\n'}
    kept=char_set(g-target)
    require(not (kept&mask),'overlap')
    leaked=mask-covered
    extra=covered-mask
    flags={}
    for a,b,k in g:
        s=text[a:b]
        x=(a,b,k)
        flags[x]=set()
        if '\n' in s or '\r' in s:
            flags[x].add('fold')
        if any(a==v or b==u for u,v,_ in g):
            flags[x].add('adjacent')
        if k=='PER' and ''.join(text.split()).count(''.join(s.split()))>=2:
            flags[x].add('repeated_PER')
    counts=dict(docs=1,mask=len(mask),neg=n-len(mask),extra=len(extra),leak=len(leaked),
          leak_text=len(leaked-gaps),mask_text=len(mask-gaps),kept=len(kept),keep_changed=len(kept&covered),
          any_extra=int(bool(extra)),any_leak=int(bool(leaked-gaps)),review=int(t['review']),
          blocked=int(t['delivery']=='blocked'),span_review=int(t['spanReview']),span_reviews=t['spanReviews'],
          default_masked=t['defaultMasked'],confirmed=t['confirmed'],propagated=t['propagated'],
          complete=sum(not (set(range(a,b))-gaps-covered) for a,b,k in target),required=len(target))
    record=dict(id=t['id'],group=d['group'],direct=sorted(direct),host=sorted(host),raw=sorted(raw),
                gold=sorted(g),target=sorted(target),errors=detail(g,direct),mask_errors=sorted(extra),
                leaks=sorted(leaked),counts=counts,actions=t['actions'],masked=t['masked'],
                delivery=t['delivery'],reasons=t['reasons'],gates=t['gates'])
    return record,g,direct,host,raw,flags


def report(items):
    g,p,h,r=set(),set(),set(),set()
    c=Counter()
    tags={k:set() for k in ['fold','adjacent','repeated_PER']}
    errors=Counter()
    for i,(d,gold,direct,host,raw,flags) in enumerate(items):
        c.update(d['counts'])
        for k in ['boundary','wrong_type','miss']:
            errors[k]+=len(d['errors'].get(k,[]))
        for s,x in zip([g,p,h,r],[gold,direct,host,raw],strict=True):
            s.update((i,*a) for a in x)
        for a,vs in flags.items():
            for v in vs:
                tags[v].add((i,*a))
    def metrics(y):
        by_type={t:count({a for a in g if a[-1]==t},{a for a in y if a[-1]==t}) for t in TYPES}
        return dict(**count(g,y),types=by_type,
                    tags={k:[len(v&y),len(v)] for k,v in tags.items()})
    return dict(direct=metrics(p),host=metrics(h),raw=count(g,r),errors=dict(errors),action=dict(c,
            false_mask=ratio(c['extra'],c['neg']),miss=ratio(c['leak_text'],c['mask_text'])))


def compact(path,obj):
    path.write_bytes(gzip.compress(json.dumps(obj,ensure_ascii=False,sort_keys=True,
          separators=(',',':'),allow_nan=False).encode(),mtime=0))


def judge(root,base,stage,run,out,strict):
    if strict:
        arms=['teacher',load(R4/'selection.json')['winner']]
    elif stage=='dev':
        arms=ORDER[:4]+sorted(load(R4/'locks.json'))
    else:
        arms=BLIND
    docs,ts,cs=check(root,base,stage,run,arms,strict)
    results={}
    logs={}
    for a in arms:
        items=[canon(t,d) for t,d in zip(ts[a],docs,strict=True)]
        groups={'all':items,'negative':[i for i in items if not i[1]]}
        for k in ['natural','challenge','contract','judgment','letter']:
            groups[k]=[i for i in items if k in i[0]['group'].split('/')[:2]]
        results[a]={k:report(v) for k,v in groups.items()}
        logs[a]=[x[0] for x in items]
        z=results[a]['all']
        m=z['direct']
        print(a,m['tp'],m['fp'],m['fn'],round(m['f1'] or 0,4),z['action']['leak_text'],
              round(results[a]['natural']['action']['false_mask'],4))
    out.mkdir(mode=0o700)
    compact(out/'cases.json.gz',logs)
    compact(out/'scores.json.gz',results)
    compact(out/'costs.json.gz',cs)
    save(out/'summary.json',{a:{'strict':v['all']['direct']['f1'],'host':v['all']['host']['f1'],
        'mask_rate':v['natural']['action']['false_mask'],'miss_chars':v['all']['action']['leak_text'],
        'tp_fp_fn':[v['all']['direct'][k] for k in ['tp','fp','fn']],'bytes':cs[a]['bytes']} for a,v in results.items()})
    if stage=='dev':
        rank=sorted(ORDER[2:],key=lambda a:(results[a]['natural']['action']['false_mask']>.03,
            -results[a]['all']['direct']['f1'],results[a]['all']['action']['leak_text'],cs[a]['bytes']))
        save(out.parent/'selection.json',dict(winner=rank[0],order=rank,dev=sha(out/'summary.json'),
                               models=sha(R4/'locks.json'),protocol=sha(R4.parent/'PROTOCOL.md')))
        print('locked',rank)


if __name__=='__main__':
    root,base,stage,run,out,mode=sys.argv[1:]
    judge(Path(root),Path(base),stage,run,Path(out),mode=='strict')
