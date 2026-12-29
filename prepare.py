"""Build a fresh execution-only directory from the verified migration and our source."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SUM = '7b942f0f5e32b1790642d60b043f64663c526893ecb42832782f4d5f9dec368a'

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def prepare(archive, work):
    manifest = archive / 'SHA256SUMS'
    if digest(manifest) != SUM:
        raise ValueError("unrecognized archive manifest")
    files = {n:h for h,n in (r.split('  ',1) for r in manifest.read_text().splitlines())}

    def approved(n):
        p = archive / n
        if p.is_symlink() or digest(p) != files[n]:
            raise ValueError(n)
        return p

    subprocess.run([sys.executable,'-B',approved('handoff/fork_b4.py'),work],check=True)
    # Only two additional archived Juscite functions. No labels, observations or adapters.
    for n in ('data/flow/quote-back.mjs','data/workspace/materials-lib/extract-ooxml.mjs'):
        dest = work/n
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(approved('B4/'+n),dest)
    # Export a rectangular set of integer cells only. Never open a task/label file.
    k = json.loads(approved('B4/kernel/kernel.json').read_bytes())
    v = json.loads((work/'lexicon.json').read_bytes())
    rows = list(dict.fromkeys(v['requests'] + v['factors'] + v['operands']))
    cols = list(dict.fromkeys(v['headings'] + list(v['methods'].values()) + v['operands']))
    i = k['words'].index
    reduced = {key:{q:{x:k[key][i(q)][i(x)] for x in cols} for q in rows}
               for key in ('compiled','input','stationary','shift','legal','base')}
    for mode, file in [('compiled','small_cross'),('input','small')]:
        tab = json.loads((work/(file+'_exact.json')).read_bytes())
        if any(reduced[mode][q][a] != val for q,row in zip(tab['q'],tab['codes'],strict=True)
               for a,val in zip(tab['a'],row,strict=True)):
            raise ValueError('B4 full-precision table mismatch')
    (work/'scores.json').write_text(json.dumps(reduced,ensure_ascii=False,separators=(',',':')))
    (work/'field.py').rename(work/'field_legacy.py')
    for p in (ROOT/'b5').iterdir():
        if p.suffix in ('.py','.mjs'):
            shutil.copyfile(p,work/p.name)
    print('Two exact tables checked, 672/672 cells. Runtime scores SHA256',digest(work/'scores.json'))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('archive',type=Path)
    p.add_argument('work',type=Path)
    a=p.parse_args()
    prepare(a.archive.resolve(),a.work.resolve())
