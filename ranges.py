"""Controlled same-topic observation change, inside a prepared G work directory.

Run once per item on the full material and once on the untouched suffix after the
first verified line. Do not count these interventions as additional source tasks.
"""
from pathlib import Path
import json,sys,tempfile
sys.path.insert(0,str(Path.cwd()))
from field import Trace, Port, Hold, reference, statute, J, read_record, digest

def check(b):
    pages=statute()
    reports=[]
    for src in [x for x in J('index.json') if 'git_blob' in x]:
        t=Trace(dict(kind='law',title=src['title'],need=['法条引用清单']),'compiled',18)
        di=t.step('read',{'url':src['url']},[],lambda:read_record(src,'law'))
        full=t.get(di)['text']
        def observe(parent):
            text=t.get(parent)['text']
            ri=t.step('references',{'text':text},[(parent,['text'],'text','identity')],
                      lambda:b.call('references',text=text))
            vi,line,c=reference(t,b,parent,ri,pages)
            events=t.events[ri:vi+1]
            param=next(e['args']['index'] for e in events if e['op']=='pdf')
            assert param==t.get(vi)['articles'][0]['index']==c['index']
            return ri,vi,line,param
        a,v,line,x=observe(di)
        assert full.count(line)==1
        start=full.index(line)+len(line)
        t.invalidate(a)
        try:
            t.get(v)
        except Hold as e:
            assert str(e)=='stale_dependency'
        else:
            raise AssertionError('stale verification available')
        assert t.get(di)['text']==full
        suffix=t.step('range',dict(start=start),[(di,['text'],'text','unaltered suffix')],
                      lambda:dict(text=full[start:]))
        try:
            bidx,w,_,y=observe(suffix)
        except Hold as e:
            if str(e) not in ('no_explicit_reference','unchanged_repeat'):
                raise
            y=str(e)
        result=dict(source=t.get(di)['source_sha'],goal=digest(t.job),start=start,first=x,second=y,
                    old_proof_blocked=True,source_retained=True,
                    rechecks=[[e['id'],e['revalidates']] for e in t.events if 'revalidates' in e],actions=[e['op'] for e in t.events],
                    receipts=[e['sha'] for e in t.events])
        if isinstance(y,int):
            t.events[suffix]['receipt']['text']=''
            try:
                t.get(w)
            except Hold as err:
                assert str(err)=='changed_receipt' and w in t.dead
            else:
                raise AssertionError('parent tamper missed')
            result['transitive_tamper_blocked']=True
        reports.append(result)
    assert any(isinstance(r['second'],int) and r['second']!=r['first'] for r in reports)
    return reports

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        b=Port(Path(tmp))
        try:
            print(json.dumps(check(b),indent=2))
        finally:
            b.close()
