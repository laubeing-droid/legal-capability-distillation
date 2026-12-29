"""One local review request or the frozen suite. No sending, filing or training."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,shutil,subprocess,sys
from prepare import prepare
from stage import stage

ROOT=Path(__file__).resolve().parent
MODES={'G':'compiled','H':'compiled','I':'compiled','P':'compiled','R':'revised','M':'fee_fix'}

def invoke(work,script,*args):
    subprocess.run([sys.executable,'-B',str(script),*args],cwd=work,check=True)

def review(group,folder,archive,inputs,title=None,kind=None):
    folder=folder.resolve()
    if any((p/'.git').exists() for p in [folder,*folder.parents] if p!=Path('/workspace')):
        raise ValueError('store outside a source repository')
    folder.mkdir(parents=True,mode=0o700)
    work=folder/'work'
    prepare(archive.resolve(),work)
    stage(work,inputs.resolve(),group)
    tasks=work/'jobs.local.json'
    jobs=json.loads(tasks.read_bytes())
    if title is not None:
        picked=[j for j in jobs if j['title']==title and (not kind or j['kind']==kind)]
        if len(picked)!=1:
            raise ValueError('unknown or ambiguous request, use one catalogue title and a kind')
        tasks.write_text(json.dumps(picked,ensure_ascii=False))
    mode=MODES[group]
    out=folder/mode
    verdict=folder/(mode+'.json')
    invoke(work,'batch.py',str(out),mode)
    invoke(ROOT,ROOT/'audit_batch.py',str(work),str(out),str(verdict))
    rows=json.loads(verdict.read_bytes())['results']
    passed=folder/'review'
    passed.mkdir()
    for r in rows:
        if r['verdict']!='pass':
            continue
        src=out/str(r['id'])/'candidate.docx'
        if sha256(src.read_bytes()).hexdigest()!=r['docx_sha']:
            raise ValueError('changed after review')
        shutil.copyfile(src,passed/f"{r['kind']}-{r['id']}.docx")
    return rows

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('group',choices=MODES)
    p.add_argument('folder',type=Path)
    p.add_argument('--archive',type=Path,default=Path('/workspace/b4-original'))
    p.add_argument('--inputs',type=Path,default=Path('/workspace/b5-sources'))
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--all',action='store_true')
    mode.add_argument('--title')
    p.add_argument('--kind',choices=['cite','date'],help='required for a single R case')
    a=p.parse_args()
    if bool(a.kind)!=(a.group=='R' and a.title is not None):
        p.error('supply --kind only when selecting a single R case')
    os.umask(0o077)
    rows=review(a.group,a.folder,a.archive,a.inputs,a.title,a.kind)
    print('Passed',sum(r['verdict']=='pass' for r in rows),'of',len(rows),'under',a.folder/'review')
    if a.title and rows[0]['verdict']!='pass':
        print('No deliverable:',rows[0]['status'],rows[0]['verdict'])
        raise SystemExit(3)
