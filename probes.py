"""Post-freeze dependency interventions on real local source text. Not extra tasks."""
import sys, json, tempfile
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from field import Trace, Port, Hold, reference, statute, J, work

def denied(fn, reason):
    try:
        fn()
    except Hold as exc:
        assert str(exc)==reason, str(exc)
        return reason
    raise AssertionError('unexpected success')

def probe(b,out):
    pages=statute()
    rows=[r for r in J('index.json') if 'git_blob' in r]
    seen=[]
    for row in rows:
        t=Trace({'kind':'law','need':['法条引用清单']},'compiled',18)
        from field import read_record
        di=t.step('read',{'url':row['url']},[],lambda:read_record(row,'law'))
        body=t.get(di)['text']
        ri=t.step('references',{'text':body},[(di,['text'],'text','identity')],
                  lambda:b.call('references',text=body))
        vi,line,c=reference(t,b,di,ri,pages)
        idx=next(e['args']['index'] for e in t.events if e['op']=='pdf')
        assert c['index']==idx and t.get(vi)['status']=='ok'
        seen.append(idx)
        denied(lambda:t.step('references',{'text':body},[],lambda:None),'unchanged_repeat')
        t.invalidate(ri)
        assert set(range(ri,vi+1))==t.dead and t.get(di)['text']==body
        denied(lambda:reference(t,b,di,ri,pages),'stale_dependency')
        t.get(di)['text']=''
        denied(lambda:t.get(di),'changed_receipt')
    assert len(set(seen))>1
    job=J('jobs.local.json')[0] | {'need':['法条引用清单']}
    stopped=work(dict(job,operation='send'),b,rows,pages,out/'send')
    assert stopped['status']=='permission_or_input' and not stopped['events']
    limited=work(job,b,rows,pages,out/'limit',budget=2)
    assert limited['status']=='budget' and len(limited['events'])==2
    # A real empty call, not a hand-supplied answer.
    t=Trace(job,'compiled',18)
    d=t.step('read',{},[],lambda:{'text':''})
    r=t.step('references',{'text':''},[(d,['text'],'text','identity')],lambda:b.call('references',text=''))
    denied(lambda:reference(t,b,d,r,pages),'no_explicit_reference')
    assert len(t.events)==2
    return dict(index_values=seen,duplicate_blocks=len(rows),downstream_invalidations=len(rows),
                retained_reads=len(rows),tamper_blocks=len(rows),empty_call_no_pdf=True,
                send_blocked=True,budget_blocked=True)

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        b=Port(Path(tmp))
        try:
            print(json.dumps(probe(b,Path(tmp))))
        finally:
            b.close()
