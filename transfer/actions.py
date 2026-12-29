"""Action-only contrast. No logits inferred from the observed argmax."""
from collections import Counter
import json
from pathlib import Path
import sys
import time
import numpy as np
from fit import PINS, HERE, center, check, dump, estimate, js, predict, read
from replay import copy_verified, invoke

FAMILIES = ('uniform','char','position','identity','char_main','shift_action','no_layer')
TAGS = ('before','after')
PREFIX = 'observed/finalfresh/'
PINS['archive'].update(json.loads((HERE/'checkpoints.json').read_bytes()))


def observe(b4,ctx,tag):
    rows,labels = [],[]
    for i,(r,d) in enumerate(zip(ctx,read(b4,PREFIX+tag+'.choices'),strict=True)):
        for j,(x,y) in enumerate(zip(r['rows'],d['choice'],strict=True)):
            labels.append(x['options'].index(y))
            target = center([int(w==y) for w in x['options']])
            rows.append((i,j,x,target))
    return rows,np.array(labels)


def fit(b4,out):
    out.mkdir(mode=0o700)
    ctx = read(b4,PREFIX+'context.json')
    check(len({r['url'] for r in ctx})==len(ctx)==10, 'group count')
    rows,labels = {},{}
    for tag in TAGS:
        rows[tag],labels[tag] = observe(b4,ctx,tag)
        dump(out/(tag+'.json'),estimate(rows[tag],'no_layer',{}))
    changed = labels['before'] != labels['after']
    summary = dict(changed=int(sum(changed)),positions={k:dict(Counter(v.tolist())) for k,v in labels.items()})
    lines, times = [],{}
    for scheme,g in [('case',lambda r:r[0]),('goal',lambda r:r[2]['goal'])]:
        for family in FAMILIES:
            preds = {}
            for tag in TAGS:
                mode = '_'.join([scheme,family,tag])
                data = rows[tag]
                start = time.perf_counter_ns()
                by = {k:estimate([r for r in data if g(r)!=k],family,{}) for k in sorted(set(map(g,data)))}
                fit_ns = time.perf_counter_ns()-start
                ns,selected,err = [],[],[]
                for r in data:
                    h = by[g(r)]
                    start = time.perf_counter_ns()
                    pred = predict(r[2],h)
                    ns.append(time.perf_counter_ns()-start)
                    selected.append(pred['index'])
                    err.append(float(np.mean((np.array(pred['centered'])-r[3])**2)))
                    lines.append(js(dict(case=r[0],row=r[1],mode=mode,selected=selected[-1],
                                         match=selected[-1]==r[3].index(max(r[3])),mse=err[-1])))
                times[mode] = dict(fit_ns=fit_ns,score_ns=sum(ns))
                dump(out/(mode+'.indices'),dict(indices=selected,ns=ns))
                y = preds[tag] = np.array(selected)
                summary[mode] = dict(mse=float(np.mean(err)),
                                     all_matches={k:int(sum(y==v)) for k,v in labels.items()},
                                     changed_matches={k:int(sum((y==v)&changed)) for k,v in labels.items()},
                                     same_case=int(sum((y==labels[tag]).reshape(-1,4).all(1))))
            correct = (preds['before']==labels['before']) & (preds['after']==labels['after'])
            summary[scheme+'_'+family] = dict(both_changed_correct=int(sum(changed & correct)),
                    predicted_changes=int(sum(preds['before']!=preds['after'])),
                    spurious_changes=int(sum((preds['before']!=preds['after']) & ~changed)))
    dump(out/'actions.json',summary)
    dump(out/'cost.json',times)
    (out/'folds.jsonl').write_text('\n'.join(lines)+'\n')


def execute(b4,fitted,private):
    private.mkdir(mode=0o700)
    engine,audit,out = (private/p for p in ['engine','audit','run'])
    out.mkdir()
    copy_verified(b4,engine,audit)
    context = read(b4,PREFIX+'context.json')
    dump(out/'context.json',context)
    for tag in TAGS:
        dump(out/(tag+'.choices'),read(b4,PREFIX+tag+'.choices'))
    modes = [s+'_'+f+'_'+t for s in ['case','goal'] for f in FAMILIES for t in TAGS]
    invoke(b4,fitted,private,engine,audit,out,context,modes,{t:(PREFIX,t) for t in TAGS})


if __name__ == '__main__':
    {'fit':fit, 'execute':execute}[sys.argv[1]](*map(Path,sys.argv[2:]))
