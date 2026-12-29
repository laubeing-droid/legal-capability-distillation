"""Run inside a prepared execution copy. No review-side imports or labels."""
import sys, os, time, resource, argparse
from pathlib import Path

ROOT=Path.cwd().resolve()
def guard(out):
    # Accidental data leakage tripwire, not a sandbox for malicious native code.
    def hook(event,args):
        if event=='socket.connect':
            raise PermissionError('offline')
        if event=='open' and isinstance(args[0], (str,bytes)):
            p=Path(os.fsdecode(args[0])).resolve()
            if p.is_relative_to('/workspace') and not (p.is_relative_to(ROOT) or p.is_relative_to(out)):
                raise PermissionError('outside execution copy')
    sys.addaudithook(hook)

NEEDS={'joint':['核查引用出处','时间跨度','公布日周年'],'fee':['生效裁判结论'],'period':['公布及施行日'],'law':['法条引用清单'],'review':['提取文书案号','生效裁判结论','裁判主旨'],
       'date':['案情梗概','提取文书案号'],'cite':['提取文书案号','裁判主旨','法条引用清单']}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('mode')
    p.add_argument('--limit',type=int)
    a=p.parse_args()
    os.umask(0o077)
    out=a.out.resolve()
    if not out.is_relative_to(ROOT.parent) or out==ROOT.parent or out.is_relative_to(ROOT):
        raise ValueError('new sibling directory required')
    out.mkdir()
    guard(out)
    try:
        open('/workspace/b4-original/B4/field_verdict.py','rb')
    except PermissionError:
        pass
    else:
        raise RuntimeError('isolation failed')
    start=time.monotonic()
    from field import work, Port, J, F, PDF, PDF_SHA, statute, dumps, MODES
    if a.mode not in MODES or F(PDF)!=PDF_SHA:
        raise ValueError('invalid mode or PDF')
    idx=J('index.json')
    jobs=J('jobs.local.json')[:a.limit]
    b=Port(out)
    try:
        pages=statute()
        setup=time.monotonic()-start
        with (out/'trace.jsonl').open('x') as f:
            for j,job in enumerate(jobs):
                if 'questions' in job:
                    job=dict(job,need=job['questions'])
                else:
                    job=dict(job,need=NEEDS[job['kind']])
                r=work(job,b,idx,pages,out/str(j),a.mode)
                print(dumps(r),file=f,flush=True)
    finally:
        b.close()
    u=resource.getrusage(0)
    v=resource.getrusage(-1)
    cost=dict(mode=a.mode,jobs=len(jobs),setup_s=setup,wall_s=time.monotonic()-start,
              python_cpu_s=u.ru_utime+u.ru_stime,node_cpu_s=v.ru_utime+v.ru_stime,
              python_maxrss_kib=u.ru_maxrss,node_maxrss_kib=v.ru_maxrss)
    (out/'cost.json').write_text(dumps(cost))
    print(dumps(cost))
