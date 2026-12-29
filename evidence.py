"""Owner-only research archive. Never put the resulting traces in a Git worktree."""
import hashlib,io,json,os,sys,tarfile
from pathlib import Path
from collections import Counter

HERE=Path(__file__).resolve().parent/'research/receipts'
TRIALS={'frozen/G':'04/G','frozen/H':'04/H','frozen/R':'04/R','post/I':'05/I','post/R':'05/R',
        'post/P':'06/P','post/M':'06/M','repairs/M':'06/repaired','post/T':'07/T'}

def sha(b):
    return hashlib.sha256(b).hexdigest()

def create(base,dest):
    if any((p/'.git').exists() for p in dest.resolve().parents if p!=Path('/workspace')):
        raise ValueError('refuse Git destination')
    check=json.loads((HERE/'08/check.json').read_bytes())
    files={}
    counts=Counter()
    for part,key in TRIALS.items():
        for mode,info in json.loads((HERE/key/'summary.json').read_bytes()).items():
            files[f'{part}/{mode}/trace.jsonl']=info['trace_sha']
    for group,info in check['summary'].items():
        files['recheck/'+group+'/'+info['cost']['mode']+'/trace.jsonl']=info['trace']
    with tarfile.open(dest,'x:xz',preset=3) as archive:
        for name,sig in sorted(files.items()):
            payload=(base/name).read_bytes()
            if sha(payload)!=sig:
                raise ValueError(name)
            item=tarfile.TarInfo(name)
            item.mode=0o600
            item.size=len(payload)
            archive.addfile(item,io.BytesIO(payload))
            counts['review' if name.startswith('recheck/') else 'trials']+=payload.count(b'\n')
    with tarfile.open(dest,'r:xz') as archive:
        for item in archive:
            if not item.isfile() or sha(archive.extractfile(item).read())!=files.pop(item.name):
                raise ValueError(item.name)
    if files:
        raise ValueError('not all traces retained')
    print(json.dumps(dict(lines=counts,sha256=sha(dest.read_bytes()),bytes=dest.stat().st_size),indent=2))

if __name__=='__main__':
    os.umask(0o077)
    create(Path(sys.argv[1]),Path(sys.argv[2]))
