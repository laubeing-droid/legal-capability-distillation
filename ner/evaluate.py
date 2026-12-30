"""Only the scoring process opens the annotations, after all predictions pass verification."""
from collections import Counter
import json
import os
from pathlib import Path
import sys
import numpy as np
from codec import Codec,decode
from teacher import load,sha,require,save,SHA,LABELS
from infer import fixture,vit
import distill_inputs as di
import gold

HERE=Path(__file__).resolve().parent
EXPECTED='f785047e4927cccf54537349c47882c6d06285e605d333c9d0878839aad2c8d6'
ARMS=['teacher','pilot','silver','gold','matched','mix','flat','mask']
TYPES=['PER','ORG','address']


def read(p):
    return [json.loads(s) for s in p.read_text().splitlines()]


def keys(rows):
    return [r['id'] for r in rows]


def freeze_check(holdout,trial,codec):
    lock=fixture(holdout/'inputs.jsonl')
    arms=['teacher','matched','mix','mask','tune'] if lock['second'] else ARMS
    if lock.get('third'):
        arms+=['rows']
    docs=read(holdout/'inputs.jsonl')
    require(len(docs)==len(set(keys(docs)))==lock['docs'],'document IDs')
    encoded=[codec.encode(d['text']) for d in docs]
    sizes=[len(r[0]) for r in encoded]
    data={'rules':read(trial/'rules.jsonl')}
    cost={'rules':load(trial/'rules_cost.json')}
    require(keys(data['rules'])==keys(docs) and len(cost['rules']['scan_ms'])==lock['docs'],'incomplete rules')
    scores={}
    for name in arms:
        p=trial/name
        cost[name]=c=load(p/'cost.json')
        if name=='teacher':
            require(c['model_sha256']==SHA and c['tau']==1.,'teacher hash')
        else:
            m=load(HERE/'results'/name/'manifest.json')
            require(c['model_sha256']==m['files']['s1.onnx']['sha256'] and c['tau']==m['tau_cal']
                and c['decoder_sha256']==sha(HERE/'viterbi.ts'),'frozen identity '+name)
        require(c['inputs_sha256']==lock['inputs'] and c['pred_sha256']==sha(p/'pred.jsonl')
                and c['raw_sha256']==sha(p/'raw.npz'),'trace hash')
        data[name]=rows=read(p/'pred.jsonl')
        require(keys(rows)==keys(docs),'incomplete predictions')
        with np.load(p/'raw.npz',allow_pickle=False) as r:
            require(sizes==r['sizes'].tolist() and r['scores'].shape==(sum(sizes),7)
                    and np.isfinite(r['scores']).all(),'tensor')
            scores[name]=zs=np.split(r['scores'],np.cumsum(sizes)[:-1])
        if name!='teacher':
            paths=vit([dict(id=i,ids=ids,z=z.tolist(),tau=c['tau']) for i,((ids,_),z)
                       in enumerate(zip(encoded,zs,strict=True))])
        for i,(row,(ids,offset),z) in enumerate(zip(rows,encoded,zs,strict=True)):
            greedy=z.argmax(1).tolist()
            require(row['greedy']==greedy and row['labels']==(greedy if name=='teacher' else paths[i]),'decode')
            for field,labels in [('entities',row['labels']),('argmax_entities',greedy)]:
                require(row[field]==decode(labels,offset,token_ids=ids,with_review=True),'projection')
    require(len({c['model_sha256'] for k,c in cost.items() if k!='rules'})==len(arms),'duplicate model')
    data['mix_argmax']=[dict(id=r['id'],entities=r['argmax_entities']) for r in data['mix']]
    p=holdout/'holdout.jsonl'
    require(sha(p)==lock.get('gold',EXPECTED),'label hash')
    truth=read(p)
    require([dict(id=x['id'],text=x['text']) for x in truth]==docs,'unaligned gold')
    return truth,encoded,data,cost,scores


def triples(row,length):
    xs=[(s['start'],s['end'],s['label']) for s in row['entities']]
    require(len(xs)==len(set(xs)) and all(0<=a<b<=length and k in TYPES for a,b,k in xs),'invalid span')
    return set(xs)


def compact(s):
    return ''.join(s.split()).casefold()


def ngrams(s):
    return {s[i:i+5] for i in range(len(s)-4)}


def pool(second=False):
    src={'silver':di.generate(20261230,4096,di.PATTERNS),'dev':di.generate(9084,192,di.DEV)}
    src.update({k:[x for x,_ in gold.annotated(getattr(gold,k))] for k in ['TRAIN','DEV','CAL']})
    if second:
        import context_data
        src['context']=context_data.generate()
    parts={k:set(map(compact,v)) for k,v in src.items()}
    require(sum(map(len,parts.values()))==len(set.union(*parts.values())),'training split collision')
    return parts


def char_set(xs):
    return {i for a,b,_ in xs for i in range(a,b)}


def overlap(x,y):
    return x[0]<y[1] and y[0]<x[1]


def detail(g,p):
    errors={}
    for x in sorted(g-p):
        h=[y for y in p if overlap(x,y)]
        key='miss' if not h else ('boundary' if any(x[2]==y[2] for y in h) else 'wrong_type')
        errors.setdefault(key,[]).append(x)
    return dict(hits=sorted(g&p),extra=sorted(p-g),**errors)


def ratio(a,b):
    return a/b if b else None


def count(g,p):
    tp=len(g&p)
    return dict(tp=tp,fn=len(g-p),fp=len(p-g),precision=ratio(tp,len(p)),recall=ratio(tp,len(g)),
                f1=ratio(2*tp,len(g)+len(p)))


def score(records,name):
    g,p=set(),set()
    stats=Counter()
    for i,d in enumerate(records):
        a,b=d['g'],d['pred'][name]
        g.update((i,*x) for x in a)
        p.update((i,*x) for x in b)
        cg,cp=char_set(a),char_set(b)
        stats.update(dict(docs=1,perfect=int(a==b),miss_chars=len(cg-cp),extra_chars=len(cp-cg),
                          pos_chars=len(cg),neg_chars=d['length']-len(cg),
                          neg_docs=int(not a),neg_fp_docs=int(not a and bool(b)),
                          covered_chars=len(cg&cp),fully_covered=sum(set(range(x,y))<=cp for x,y,k in a),
                          extra_disjoint=sum(not any(overlap(x,y) for x in a) for y in b)))
        diff=detail(a,b)
        for kind in ['miss','boundary','wrong_type']:
            stats[kind]+=len(diff.get(kind,[]))
        for key,xs in d['slices'].items():
            stats[key+'_n']+=len(xs)
            stats[key+'_tp']+=len(xs&b)
            stats[key+'_docs']+=int(bool(xs))
            stats[key+'_complete']+=int(bool(xs) and xs<=b)
    total=count(g,p)
    require(stats['miss']+stats['boundary']+stats['wrong_type']==total['fn'],'FN partition')
    return dict(exact=total,classes={k:count({x for x in g if x[-1]==k},{x for x in p if x[-1]==k})
                       for k in TYPES},any_overlap=len(g)-stats['miss'],**stats)


def pair(records,a,b):
    d=Counter()
    for r in records:
        g,x,y=r['g'],r['pred'][a],r['pred'][b]
        d.update(dict(both=len(g&x&y),left_only=len((g&x)-y),right_only=len((g&y)-x),
                      neither=len(g-x-y),same_extra=len((x&y)-g),
                      right_has_more_hits=int(len(g&y)>len(g&x)),left_has_more_hits=int(len(g&x)>len(g&y))))
    return d


def project(encoded,g):
    ids,offsets=encoded
    labels=np.zeros(len(ids),dtype=int)
    for a,b,k in g:
        ix=[i for i,(u,v) in enumerate(offsets) if u<v and u<b and v>a]
        if not ix or offsets[ix[0]][0]!=a or offsets[ix[-1]][1]!=b:
            return None
        labels[ix]=LABELS.index('I-'+k)
        labels[ix[0]]=LABELS.index('B-'+k)
    return labels[1:-1]


def logp(z):
    return z-np.logaddexp.reduce(z,axis=1,keepdims=True)


def reliability(z,t):
    lp=logp(z)
    p=np.exp(lp)
    conf=p.max(1)
    ok=p.argmax(1)==t
    bins=np.minimum(9,(10*conf).astype(int))
    hist=[]
    for j in range(10):
        ix=bins==j
        hist.append([int(ix.sum()),int(ok[ix].sum()),float(conf[ix].sum())])
    return dict(nll=float(-lp[np.arange(len(t)),t].mean()),ece10=sum(abs(a-b) for _,a,b in hist)/len(t),
                hist_n_correct_sumconf=hist,brier=float(((p-np.eye(7)[t])**2).sum(1).mean()),
                argmax_accuracy=float(ok.mean()))


def probabilities(records,scores,cost):
    valid=[d for d in records if d['target'] is not None]
    t=np.concatenate([d['target'] for d in valid])
    z={k:np.concatenate([s[d['index']][1:-1] for d in valid]).astype(np.float64) for k,s in scores.items()}
    u=z['teacher']
    out={}
    for k,v in z.items():
        kl=(np.exp(logp(u))*(logp(u)-logp(v))).sum(1)
        hit_t=u.argmax(1)==t
        hit_s=v.argmax(1)==t
        out[k]=dict(tokens=len(t),docs=len(valid),excluded_unaligned_docs=len(records)-len(valid),
                    raw=reliability(v,t),calibrated=reliability(v/cost[k]['tau'],t),
                    kl_teacher_raw=float(kl.mean()),teacher_agreement=float((v.argmax(1)==u.argmax(1)).mean()),
                    doc_mean_kl=float(np.mean([a.mean() for a in np.split(kl,np.cumsum([len(d['target']) for d in valid])[:-1])])),
                    teacher_wrong_student_right=int((~hit_t&hit_s).sum()),teacher_right_student_wrong=int((hit_t&~hit_s).sum()))
    return out


def evaluate(root,holdout,trial,out):
    truth,encoded,data,cost,scores=freeze_check(holdout,trial,Codec(root/'vocab.txt'))
    lock=fixture(holdout/'inputs.jsonl')
    pools=pool(lock['second'])
    trained=pools['TRAIN']|pools['silver']
    all_docs=set.union(*pools.values())
    if lock['second']:
        trained|=pools['context']
        prior=holdout.parent/'holdout'/'inputs.jsonl'
        require(not fixture(prior)['second'],'first set lock')
        all_docs.update(compact(d['text']) for d in read(prior))
    gramsets=[ngrams(x) for x in all_docs]
    if lock.get('third'):
        from row_data import generate
        queries,_=generate(root)
        more=set(map(compact,queries))
        require(not all_docs.intersection(more),'lexical probe overlap')
        trained.update(more)
        all_docs.update(more)
        prior2=holdout.parent/'holdout2'/'inputs.jsonl'
        require(fixture(prior2)['second'] and not fixture(prior2).get('third'),'second set lock')
        all_docs.update(compact(d['text']) for d in read(prior2))
        gramsets=[ngrams(x) for x in all_docs]
    ids=set(np.flatnonzero(np.load(HERE/'results/mix/weights.npz',allow_pickle=False)['emb.weight'].any(axis=1)))
    if lock.get('third'):
        coverage={name:set(np.flatnonzero(np.load(HERE/'results'/name/'weights.npz',
                           allow_pickle=False)['emb.weight'].any(axis=1))) for name in ['tune','rows']}
    records=[]
    trace=[]
    for i,d in enumerate(truth):
        text=d['text']
        doc=compact(text)
        require(doc not in all_docs,'holdout overlap')
        gram=ngrams(doc)
        near=max(len(gram&gs)/max(1,len(gram|gs)) for gs in gramsets)
        g=triples(d,len(text))
        surf={x:compact(text[x[0]:x[1]]) for x in g}
        names=Counter(s for x,s in surf.items() if x[2]=='PER')
        seen={x for x,s in surf.items() if any(s in doc for doc in trained)}
        any_seen={x for x,s in surf.items() if any(s in doc for doc in all_docs)}
        token_ids,offsets=encoded[i]
        unknown={x for x in g if any(k not in ids and a<b and x[0]<b and a<x[1] for k,(a,b) in zip(token_ids,offsets))}
        slices=dict(linebreak={x for x in g if '\n' in text[x[0]:x[1]]},
                    repeated={x for x in g if x[2]=='PER' and names[surf[x]]>1},
                    adjacent={x for x in g if any(x[0]==y[1] or x[1]==y[0] for y in g)},
                    long_org={x for x in g if x[2]=='ORG' and len(surf[x])>=15},
                    train_seen=seen,unshared=g-any_seen,unseen_id=unknown,known_ids=g-unknown)
        if lock.get('third'):
            for name,covered in coverage.items():
                slices[name+'_missing_embedding']={x for x in g if any(k not in covered and
                        a<b and x[0]<b and a<x[1] for k,(a,b) in zip(token_ids,offsets))}
        pred={name:triples(rows[i],len(text)) for name,rows in data.items()}
        records.append(dict(index=i,group=d['group'].split('/')[0],g=g,pred=pred,slices=slices,
                            near=near,length=len(text),target=project(encoded[i],g)))
        trace.append(dict(id=d['id'],group=d['group'],length=len(text),gold=sorted(g),max_5gram_jaccard=near,
                     slices={k:sorted(v) for k,v in slices.items()},arms={n:detail(g,p) for n,p in pred.items()}))
    result={}
    groups=[('new',lock['docs'])] if lock['second'] else [('new',40),('lca',19)]
    pairs=[('teacher','mix'),('matched','mix'),('mix','mask'),('teacher','mask'),('mix_argmax','mix')]
    pairs+=([('mask','tune'),('teacher','tune')] if lock['second'] else [('silver','mix'),('flat','mix')])
    if lock.get('third'):
        pairs+=[('tune','rows'),('teacher','rows')]
    for s,n in groups:
        r=[d for d in records if d['group']==s]
        require(len(r)==n,'group count')
        result[s]=dict(docs=n,max_5gram_jaccard=max(d['near'] for d in r),exact_doc_overlap=0,
                 metrics={k:score(r,k) for k in data},tokens=probabilities(r,scores,cost),
                 pairs={a+'__'+b:pair(r,a,b) for a,b in pairs})
        print(s,[(k,*(a['exact'][v] for v in ['tp','fp','fn'])) for k,a in result[s]['metrics'].items()])
    out.mkdir(mode=0o700)
    save(out/'scores.json',result)
    save(out/'cost.json',cost)
    with (out/'cases.jsonl').open('x') as f:
        for r in trace:
            f.write(json.dumps(r,ensure_ascii=False,separators=(',',':'))+'\n')


if __name__=='__main__':
    os.umask(0o077)
    evaluate(*map(Path,sys.argv[1:]))
