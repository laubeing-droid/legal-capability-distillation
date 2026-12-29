"""Retrospective logit approximation. No verdicts or execution logs."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
import math
from pathlib import Path
import resource
import sys
import time
import numpy as np
from formula import center, features, inputs, key, predict, probabilities

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / 'assets.json').read_bytes())
METHODS = ('uniform','char','position','identity','no_layer','full','shift','gram')


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(d, path):
    raw = (d / path).read_bytes()
    check(sha256(raw).hexdigest() == PINS['archive'][path], path)
    return json.loads(raw)


def js(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False,
                      allow_nan=False, separators=(',', ':'))


def dump(path, obj):
    path.write_text(js(obj)+'\n')


def prompt(row):
    q, xs = inputs(row)
    menu = ' '.join(chr(65+i)+'.'+x for i,x in enumerate(xs))
    return ('<|im_start|>user\n检索工作台。案名'+row['title']+'。任务'+q+'。'+row['last']+
            '。选下一项，只答字母。\n'+menu+'<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n')


def history(d):
    c = read(d,'observed/native/context.json')
    data = read(d,'observed/native/base_logits.choices')
    cost = read(d,'observed/native/base_cost.json')
    check(cost['meta']==PINS['base']==read(d,'kernel/base.json')['inputs'], 'revision')
    check(cost['selected_same'] and not cost['explicit'], 'head')
    g = read(d,'kernel/kernel.json')
    ix = {w:i for i,w in enumerate(g['words'])}
    kernel, rows = {}, []
    check(len(c)==len({i['url'] for i in c})==10,'grouping')
    for i,(r,t) in enumerate(zip(c,data,strict=True)):
        check(len(r['rows'])==4 and r['i']==i, 'case order')
        check(sha256(js(list(map(prompt,r['rows']))).encode()).hexdigest()==t['input_sha'],'prompt hash')
        for j,(a,z,v) in enumerate(zip(r['rows'],t['scores'],t['choice'],strict=True)):
            goal, xs = inputs(a)
            check(len(xs)==len(z) and xs[z.index(max(z))]==v and all(map(math.isfinite,z)), 'scores')
            for x in xs:
                kernel[key(goal,x)] = g['base'][ix[goal]][ix[x]] / 1e6
            rows.append((i,j,a,center(z)))
    return rows,kernel


def estimate(training,family,k):
    if family in ('uniform','char'):
        return dict(family=family,weights=({'J':1.} if family=='char' else {}),similarity={})
    blocks = [features(x[2],family,k) for x in training]
    keys = sorted({s for b in blocks for row in b for s in row})

    def block(b):
        f = np.array([[r.get(s,0.) for s in keys] for r in b])
        return f - f.mean(0)

    x = np.concatenate(list(map(block,blocks)))
    y = np.concatenate([x[3] for x in training])
    w = np.linalg.solve(x.T@x + np.eye(len(keys)),x.T@y)
    check(np.max(np.abs(x.T@(x@w-y)+w)) < 1e-9,'normal equation')
    return dict(family=family,weights=dict(zip(keys,w.tolist())),
                similarity=k if family in ('gram','shift','full') else {})


def metrics(z,b):
    p,q = probabilities(z), b['p']
    return dict(kl=sum(v*math.log(v/u) for v,u in zip(p,q)),
                tv=sum(abs(v-u) for v,u in zip(p,q))/2,
                mae=sum(abs(v-u) for v,u in zip(z,b['centered']))/len(z),
                top=int(z.index(max(z))==b['index']))


def report(a):
    return {k:sum(x[k] for x in a)/len(a) for k in a[0]} | dict(
        matches=sum(x['top'] for x in a),max_kl=max(x['kl'] for x in a))


def contrast(a,b):
    delta = [sum(u['kl']-v['kl'] for u,v in zip(a[i:i+4],b[i:i+4]))/4 for i in range(0,len(a),4)]
    obs = abs(sum(delta))
    tail = sum(abs(sum(v*s for v,s in zip(delta,sign))) >= obs-1e-13
               for sign in product([-1,1],repeat=len(delta)))
    return dict(by_case=delta,mean=sum(delta)/len(delta),positive=sum(v>0 for v in delta),
                sign_flip_tail=tail/(2**len(delta)))


def study(rows,k,out):
    pub = dict(n_cases=len(set(x[0] for x in rows)),rows=len(rows),options=sum(len(x[3]) for x in rows),
               ties=sum(z.count(max(z))>1 for *_,z in rows),
               positions=dict(Counter(z.index(max(z)) for *_,z in rows)))
    stats, lines = {}, []
    for scheme,group in [('case',lambda x:x[0]),('goal',lambda x:x[2]['goal'])]:
        errors = {}
        pub[scheme] = {}
        for f in METHODS:
            folds = {}
            t = time.perf_counter_ns()
            for g in sorted(set(map(group,rows))):
                train = [x for x in rows if group(x)!=g]
                folds[g] = estimate(train,f,k)
            fit_ns = time.perf_counter_ns()-t
            pred, scores, times = [], [], []
            for x in rows:
                i,j,r,z = x
                h = folds[group(x)]
                t = time.perf_counter_ns()
                y = predict(r,h)
                times.append(time.perf_counter_ns()-t)
                scores.append(metrics(z,y))
                pred.append(y['index'])
                lines.append(js(dict(case=i,row=j,scheme=scheme,method=f,
                                     selected=y['index'],**scores[-1])))
            errors[f] = scores
            pub[scheme][f] = report(scores)
            stats[scheme+'/'+f] = dict(fit_ns=fit_ns,score_ns=sum(times))
            dump(out/(scheme+'_'+f+'.indices'),dict(indices=pred,ns=times))
        for a,b in [('uniform','position'),('position','identity'),('position','full'),
                    ('no_layer','full'),('shift','full'),('identity','full')]:
            pub[scheme][a+'-minus-'+b] = contrast(errors[a],errors[b])
    (out/'folds.jsonl').write_text('\n'.join(lines)+'\n')
    for f in ('full','identity','position','gram'):
        h = estimate(rows,f,k)
        dump(out/(f+'.json'),h)
        for x in rows:
            predict(x[2],h)
    dump(out/'comparison.json',pub)
    dump(out/'cost.json',dict(methods=stats,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))


if __name__=='__main__':
    src, out = map(Path,sys.argv[1:])
    out.mkdir(mode=0o700)
    study(*history(src),out)
