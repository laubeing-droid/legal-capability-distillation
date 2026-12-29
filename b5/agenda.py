"""Finite typed requirements. Choose a ready producer from live evidence only."""
from policy import rank
from transitions import collect_header, duration, anniversary

# Produced slot -> required slots, semantic request, competing tools.
# Method aliases and prerequisites are human specifications, not inferred scores.
SCHEMA={
    'dates': (('source',),'原文段落摘录',('quote','scan','money')),
    'claims': (('source',),'法条引用清单',('references','scan','money')),
    'citation': (('claims','source'),'核查引用出处',('verify','hold')),
    'elapsed': (('dates',),'时间跨度',('date','execution','notice')),
    'year': (('dates',),'截止日期',('date','hold')),
}
GOALS={'核查引用出处':'citation','时间跨度':'elapsed','公布日周年':'year'}

def ready(t,facts):
    waiting={}
    choices=[]
    def need(name):
        if name in facts or name in waiting:
            return
        parents,q,options=SCHEMA[name]
        missing=[x for x in parents if x not in facts]
        waiting[name]=missing
        if not missing:
            scores=rank(t.key,q,options)
            choices.append((scores[0][0],name,scores))
        for x in missing:
            need(x)
    for goal in t.gaps:
        need(GOALS[goal])
    if not choices:
        return None
    choices.sort(key=lambda x:(-x[0],x[1]))
    if t.mode=='reverse_ready':
        choices.reverse()
    _,name,scores=choices[0]
    t.menu.append(dict(ready=choices,chosen=name,waiting=waiting,available=sorted(facts),
                       others='missing inputs or lower priority'))
    return name,scores[0][1]

def search(t,b,index,reader,hold):
    topic=t.job['title']
    stem='最高人民法院关于审理'+topic+'案件'
    banned={}
    query=topic
    parents=[]
    for _ in range(3):
        op=t.select('按案名查找' if not banned else '重新检索',
                    [n for n in ('overlap','vector','bm25') if n not in banned],banned.copy())
        k=t.step(op,dict(query=query),parents,lambda:b.call(op,query=query))
        hits=t.get(k)
        possible=[j for j,z in enumerate(hits) if z['title'].startswith(stem)]
        if possible==[0] and len(hits)>1 and hits[0]['score']>hits[1]['score']:
            matches=[r for r in index if r['title'].startswith(stem)]
            if len(matches)!=1 or matches[0]['url']!=hits[0]['url']:
                raise hold('nonunique_source')
            row=matches[0]
            doc=t.step('read',dict(url=row['url']),[(k,[0,'url'],'url','identity')],
                       lambda:reader(row,'joint'))
            if not any(''.join(x.split()).strip('#*《》')==''.join(row['title'].split())
                       for x in t.get(doc)['text'].splitlines()):
                raise hold('source_title_mismatch')
            return doc,hits[0]['title'],k
        banned[op]='no_unique_leader_for_topic'
        t.events[k]['issue']=banned[op]
        if t.mode in ('fixed','no_search_retry'):
            break
        if len(possible)==1:
            j=possible[0]
            query=hits[j]['title']
            parents=[(k,[j,'title'],'query','identity')]
        elif query==topic:
            parents=[(k,[],'retry','no unique title, retain original topic')]
    raise hold('search_failed')

def combine(t,b,di,p,deps,proof,pages,reference,hold):
    required=list(t.job['need'])
    facts={'source':di}
    while True:
        t.gaps=[q for q in required if GOALS[q] not in facts]
        if not t.gaps:
            return
        pick=ready(t,facts)
        if pick is None:
            raise hold('no_producer')
        slot,op=pick
        if op=='hold':
            raise hold('selected_review')
        if slot=='claims':
            if op!='references':
                raise hold('wrong_reference_reader')
            text=t.get(di)['text']
            facts[slot]=t.step(op,dict(text=text),[(di,['text'],'text','identity')],
                               lambda:b.call(op,text=text))
        elif slot=='dates':
            if op!='quote':
                raise hold('wrong_header_reader')
            facts[slot],order=collect_header(t,di,p,deps,proof,hold)
        elif slot=='elapsed':
            facts[slot]=duration(t,b,facts['dates'],order,p,deps,hold)
        elif slot=='year':
            facts[slot]=anniversary(t,facts['dates'],order,p,deps)
        elif slot=='citation':
            t.gaps=['核查引用出处']+[q for q in t.gaps if q!='核查引用出处']
            vi,line,c=reference(t,b,di,facts['claims'],pages)
            p.update(cite_line=line,citation=c)
            proof.extend([line,c['raw']])
            deps.extend([(di,['text'],'cite_line','line at verified anchor'),
                         (facts['claims'],[],'citation.raw','first explicit match'),
                         (vi,['articles',0],'citation','verified PDF heading')])
            facts[slot]=vi
