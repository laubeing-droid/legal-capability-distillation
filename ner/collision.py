"""Controlled T21/T72-style counterexample search on the shipped research weights.
No training, no holdout, no claim that these dependent contrasts are new test cases."""
from pathlib import Path
import sys
import numpy as np
from teacher import verify,sha,run,session,feeds,save,load,require,MODEL,SHA
from codec import Codec,decode
from export import formula
from infer import check_student,vit

HERE=Path(__file__).resolve().parent
# Deliberately chosen AFTER seeing which embedding rows remain at zero.
PAIRS=[('赖薇','盗窃'),('祁珊','欺诈'),('冉蕾','贿赂'),('焦峻','走私'),
       ('靳琦','抢劫'),('詹斐','索贿'),('麦璐','碰撞'),('牟骏','噪声')]
CONTEXTS=[('证人在庭审中提到了','。'),('双方均否认与','有关。'),
          ('第一次询问笔录中也提及','。'),('调查人员随后询问了有关','的情况。')]


def check(root,asset,out):
    verify(root)
    ref=HERE/'results/tune'
    require(sha(ref/'manifest.json')==sha(asset/'manifest.json'),'tune lock')
    path,tau=check_student(asset,root)
    s,t=session(path),session(root/MODEL)
    tok=Codec(root/'vocab.txt')
    require(sha(ref/'weights.npz')==load(ref/'manifest.json')['weights_sha256'],'parameter lock')
    w=dict(np.load(ref/'weights.npz',allow_pickle=False))
    traces=[]
    for c,(prefix,suffix) in enumerate(CONTEXTS):
        xs=[tok.encode(prefix+term+suffix) for pair in PAIRS for term in pair]
        ids=[a for a,b in xs]
        a=len(prefix)+1
        local=[tuple(row[a:a+2]) for row in ids]
        require(len(set(local))==2*len(PAIRS) and all(100 not in v for v in local),'distinct encoded terms')
        require(all(x!=y for left,right in zip(local[::2],local[1::2]) for x,y in zip(left,right)),
                'different ID at each contrasted position')
        require(not w['emb.weight'][np.array(ids)[:,a:a+2]].any(),'nonzero row')
        zt=np.stack(run(t,ids))
        zs=np.stack(run(s,ids))
        stages={}
        def probe(k,v):
            stages[k]=bool(np.all(v==v[0]))
            return v
        npz=formula(w,feeds(ids),probe)
        require(all(stages.values()) and np.all(zs==zs[0]) and np.allclose(zs,npz,atol=1e-4),'collision lost')
        student=vit([dict(id=i,ids=row,z=z.tolist(),tau=tau) for i,(row,z) in enumerate(zip(ids,zs))])
        require(all(p==student[0] for p in student),'decoder dependence')
        for j in range(len(PAIRS)):
            def record(i):
                off=xs[i][1]
                y=zt[i].argmax(1)
                def entities(v):
                    return [(r['start'],r['end'],r['label']) for r in decode(v,off,token_ids=ids[i])]
                target=[(len(prefix),len(prefix)+2,'PER')] if i%2==0 else []
                return dict(gold=target,teacher=entities(y),student=entities(student[i]),
                            teacher_local_logits=zt[i,a:a+2].tolist(),student_local_logits=zs[i,a:a+2].tolist())
            x,y=record(2*j),record(2*j+1)
            traces.append(dict(context=c,pair=j,full_scores_equal=True,stages_equal=stages,
              teacher_distinct=x['teacher']!=y['teacher'],
              teacher_both_right=x['teacher']==x['gold'] and y['teacher']==y['gold'],
              student_both_right=x['student']==x['gold'] and y['student']==y['gold'],left=x,right=y))
    result=dict(teacher=SHA,student=sha(path),source=sha(__file__),pairs=len(traces),
        teacher_distinct=sum(x['teacher_distinct'] for x in traces),
        teacher_both=sum(x['teacher_both_right'] for x in traces),
        student_both=sum(x['student_both_right'] for x in traces),traces=traces)
    save(out,result)
    print({k:v for k,v in result.items() if k!='traces'})


if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
