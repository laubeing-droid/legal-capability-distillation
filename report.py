"""Export only hashes, non-identifying labels, action names and aggregate receipts."""
import json, sys, hashlib
from pathlib import Path
from collections import Counter

def compact(x):
    return json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(',',':'))

def collect(folder, target):
    target.mkdir(exist_ok=False)
    summary={}
    with (target/'attempts.jsonl').open('x') as out:
        for report in sorted(folder.glob('*.json')):
            data=json.loads(report.read_bytes())
            mode=report.stem
            trace=folder/mode/'trace.jsonl'
            assert hashlib.sha256(trace.read_bytes()).hexdigest()==data['trace_sha']
            bykind={}
            rows=data['results']
            with trace.open() as src:
                for row,line in zip(rows,src,strict=True):
                    assert hashlib.sha256(line.encode()).hexdigest()==row['trace_sha']
                    raw=json.loads(line)
                    # Keep full input, output, evaluated text and unredacted provenance off Git.
                    path=[dict(op=e['op'],args=e['args_sha'],receipt=e['sha'],
                               parents=sorted(set(x['event'] for x in e['from'])),
                               ns=e['ns']) for e in raw['events']]
                    row['steps']=path
                    print(compact(row),file=out)
            for k in sorted(set(r['kind'] for r in rows)):
                z=[r for r in rows if r['kind']==k]
                bykind[k]=dict(total=len(z),passed=sum(r['verdict']=='pass' for r in z),
                    stopped=sum(r['verdict']=='stop' for r in z),
                    stopped_sufficient=sum(r['verdict']=='stop' and r['source']=='sufficient' for r in z),
                    rejected=sum(r['verdict'] not in ('pass','stop') for r in z),
                    issue_then_pass=sum(bool(r['flags']) and r['verdict']=='pass' for r in z),
                    steps=sum(len(r['steps']) for r in z),read_bytes=sum(r['bytes_read'] for r in z),
                    statuses=Counter(r['status'] for r in z),verdicts=Counter(r['verdict'] for r in z))
            summary[mode]={k:v for k,v in data.items() if k!='results'} | {'groups':bykind}
            print(folder.name,mode,[(k,v['passed'],v['stopped_sufficient'],v['rejected'])for k,v in bykind.items()])
    (target/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')

if __name__=='__main__':
    collect(Path(sys.argv[1]),Path(sys.argv[2]))
