"""Only invoke the pinned pre-existing B4 workflow, then its separate evaluator."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from fit import METHODS, check, dump, js, read

MANIFEST = '7b942f0f5e32b1790642d60b043f64663c526893ecb42832782f4d5f9dec368a'


def copy_verified(b4, engine, audit):
    manifest = (b4.parent/'SHA256SUMS').read_bytes()
    check(hashlib.sha256(manifest).hexdigest()==MANIFEST,'manifest')
    shared = {'index.json','jobs.json'}
    runner = {'native_exec.py','fresh.py','run.py','choices.py','plan.py','canonical.py',
              'kernel/kernel.json','protocol.json','policy.json','lexicon.json','bridge.mjs'}
    verifier = {'judge.py','fresh_judge.py'}
    for line in manifest.decode().splitlines():
        h,name = line.split('  ',1)
        if not name.startswith('B4/'):
            continue
        name = name[3:]
        for target,accept in [(engine, name in runner or name.startswith(('data/cases/','data/legal/','data/compiler_core/','data/official/','data/deadline_'))),
                              (audit, name in verifier or name.startswith('data/cases/'))]:
            if name not in shared and not accept:
                continue
            path = target/name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(b4/name,path)
            check(hashlib.sha256(path.read_bytes()).hexdigest()==h, name)


def strip_times(x):
    return dict(artifact=x['artifact'],status=x['status'],job=x['job'],choices=x['choices'],
                events=[{k:v for k,v in y.items() if k!='ns'} for y in x['events']])


def load(path):
    return json.loads(path.read_bytes())


def replay(b4, fitted, private):
    private.mkdir(mode=0o700)
    engine,audit,out = (private/p for p in ['engine','audit','run'])
    out.mkdir()
    copy_verified(b4,engine,audit)
    context = read(b4,'observed/native/context.json')
    check(context==read(b4,'observed/finalfresh/context.json'),'inputs')
    dump(out/'context.json',context)
    teacher = read(b4,'observed/native/base_logits.choices')
    dump(out/'teacher.choices',[dict(choice=t['choice'],ms=t['ms']) for t in teacher])
    modes = [s+'_'+f for s in ['case','goal'] for f in METHODS]
    invoke(b4,fitted,private,engine,audit,out,context,modes,{'teacher':('observed/native/','base_logits')})


def invoke(b4,fitted,private,engine,audit,out,context,modes,archives):
    for name in modes:
        x = load(fitted/(name+'.indices'))
        check(len(x['indices'])==len(x['ns'])==40,'missing decision')
        groups = []
        for i,r in enumerate(context):
            idx = x['indices'][4*i:4*i+4]
            check(all(0 <= j < len(a['options']) for a,j in zip(r['rows'],idx,strict=True)), 'bounds')
            groups.append(dict(choice=[a['options'][j] for a,j in zip(r['rows'],idx)],
                               ms=sum(x['ns'][4*i:4*i+4])/1e6))
        dump(out/(name+'.choices'),groups)
    for cwd,script in [(engine,'native_exec.py'), (audit,'fresh_judge.py')]:
        with (private/(script+'.log')).open('xb') as log:
            subprocess.run([sys.executable,'-B',script,str(out.resolve())],cwd=cwd,
                           stdout=log,stderr=subprocess.STDOUT,check=True)
    verdict = load(out/'verdict.json')
    times, results, lines = {}, {}, []
    for name in list(archives)+modes:
        runs = load(out/(name+'.run'))
        check(len(runs)==10, 'count')
        if name in archives or name=='case_char':
            prefix,mode = archives.get(name,('observed/finalfresh/','direct_string'))
            old = read(b4,prefix+mode+'.run')
            check(list(map(strip_times,runs))==list(map(strip_times,old)),name+' events')
            check(verdict[name]['verdicts']==read(b4,prefix+'verdict.json')[mode]['verdicts'],name+' verdict')
        times[name] = dict(decide_ms=verdict[name]['decide_ms'],
                           replay_ns=sum(x['action_ns'] for x in runs))
        results[name] = {k:v for k,v in verdict[name].items() if k!='decide_ms'}
        for x,v in zip(runs,results[name]['verdicts'],strict=True):
            steps = [dict(op=a['op'],digest=hashlib.sha256(js(a).encode()).hexdigest())
                     for a in strip_times(x)['events']]
            lines.append(js(dict(mode=name,case=x['job'],status=x['status'],verdict=v,
                                 steps=steps,artifact=x['artifact'])))
    dump(private/'replay.json',results)
    dump(private/'replay_cost.json',times)
    (private/'receipts.jsonl').write_text('\n'.join(lines)+'\n')
    print({k:v['total'] for k,v in results.items()})


if __name__=='__main__':
    replay(*map(Path,sys.argv[1:]))
