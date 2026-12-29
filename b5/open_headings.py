"""Project new requests onto the frozen B4 phrase kernel, then solve an injection."""
from pocket import choose
from policy import S, LEX, value

def features(s):
    return {s[i:i+n] for n in (1,2,3) for i in range(len(s)-n+1)}

def anchors(text):
    observed=features(text)
    terms=[]
    for label in LEX['requests']:
        words=features(label)
        match=sum(len(w)**2 for w in words & observed)
        size=sum(len(w)**2 for w in words)
        score=1000000*match*match//size
        if score:
            terms.append((score,label))
    return sorted(terms,reverse=True)[:3]

def assignment(goals,options,mode,projection=True):
    rows=[]
    weights=[]
    for g in goals:
        terms=anchors(g)
        if mode in ('chars','order'):
            cells=[value(mode,g,a) for a in options]
        else:
            if not terms:
                return None
            if not projection:
                terms=[(1,terms[0][1])]
            scale=sum(w for w,_ in terms)
            cells=[sum(w*S[mode][q][a] for w,q in terms)//scale for a in options]
        rows.append(cells)
        weights.append(terms)
    z=[0]*len(goals)
    d=choose(goals,options,dict(q=goals,a=options,stride=1,epsilon=z,offset=z,codes=rows))
    return dict(d,projection=weights,cells=rows)

BOUNDED={'bounded','bounded_chars','strict','bounded_input','bounded_base',
         'bounded_direct','bounded_plain','bounded_short','bounded_no_repair','bounded_wide'}

def gate(t,item,hold):
    # Compare the proposed role to every contract heading, including unavailable ones.
    if t.mode not in BOUNDED:
        return
    lexicon=LEX['headings']
    d=assignment([item['need']],lexicon,t.key)
    scores=d['cells'][0]
    lost=max(scores)-item['weight']
    width=max(scores)-min(scores)
    divisor=len(scores)//(2 if t.mode=='bounded_wide' else 1)
    permitted=0 if t.mode=='strict' else width//divisor
    t.menu.append(dict(contract=lexicon,values=scores,lost=lost,max_loss=permitted))
    if width==0 or lost>permitted:
        raise hold('weak_evidence_type')

def collect(t,di,hold):
    record=t.get(di)
    options=sorted(record['headings'])
    remaining=list(t.job['questions'])
    picked={}
    while remaining:
        if len(options)<len(remaining):
            raise hold('not_enough_sections')
        t.gaps=remaining.copy()
        d=assignment(remaining,options,t.key,t.mode!='nearest')
        if not d or not d.get('plans'):
            raise hold('outside_vocabulary')
        t.menu.append(dict(options=options.copy(),allocation=d,others='lower assignment or tie'))
        if d['gap']==0 and t.mode!='order':
            raise hold('section_tie')
        item=max(d['plans'][0]['pairs'],key=lambda r:r['weight'])
        gate(t,item,hold)
        name,goal=item['action'],item['need']
        i=t.step('quote',dict(source_sha=record['source_sha'],heading=name),
                 [(di,['headings',name],'text','projected request assignment')],
                 lambda:record['headings'][name])
        picked[goal]=(name,i)
        options.remove(name)
        remaining.remove(goal)
    return [picked[q] for q in t.job['questions']]
