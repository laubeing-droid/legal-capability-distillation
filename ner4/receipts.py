"""Verify every saved run and keep the numerical evidence without documents or teacher parameters."""
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import sys,gzip,json
import numpy as np
from teacher import load,save,sha,require
from predict import R4,read,asset,BLIND
from judge import check


def archive(root,base,dst):
    selected=load(R4/'selection.json')
    require(selected['protocol']==sha(R4.parent/'PROTOCOL.md') and selected['models']==sha(R4/'locks.json')
            and selected['dev']==sha(R4/'dev/summary.json'),'freeze')
    winner=selected['winner']
    kilo={}
    manifest={}
    with ZipFile(dst/'receipts.zip','x') as f:
        for stage,run,names,strict in (
          ('dev','devrun',BLIND[:4]+sorted(load(R4/'locks.json')),False),
          ('blind','blindrun',BLIND,False),
          ('blind','strictrun',['teacher',winner],True),
          ('kilo','kilo',['rules','tune',winner,'teacher'],False)):
            if stage!='kilo':
                check(root,base,stage,run,names,strict)
            for a in names:
                path=base/run/a
                c=load(path/'cost.json')
                file,tau=asset(root,base,a)
                require(c['name']==a and c['stage']==stage and c['strict']==strict and
                        c['sha']==(sha(file) if file else None) and c['tau']==tau and
                        c['trace']==sha(path/'trace.jsonl') and c['raw']==sha(path/'raw.npz'),'output')
                require(c['repeats']==(2 if run=='blindrun' else 1) and
                        len(c['samples'])==c['docs']*c['repeats'],'measurement count')
                if stage=='kilo':
                    require(c['docs']==16,'1000-character timing')
                    kilo[a]=c
                    continue
                if strict:
                    require(c['raw']==load(base/'blindrun'/a/'cost.json')['raw'],'strict logits')
                files=['cost.json','trace.jsonl']
                if not strict and a!='rules':
                    files.append('raw.npz')
                for name in files:
                    p=path/name
                    key=p.relative_to(base).as_posix()
                    info=ZipInfo(key)
                    info.external_attr=0o600<<16
                    f.writestr(info,p.read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
                    manifest[key]=sha(p)
        require(len({c['inputs'] for c in kilo.values()})==1,'throughput input')
    save(dst/'kilo.json',kilo)
    save(dst/'files.json',manifest)
    print(len(manifest),sha(dst/'receipts.zip'))


def unpack(dst):
    import hashlib
    files=load(R4/'files.json')
    with ZipFile(R4/'receipts.zip','r') as f:
        require(len(files)==len(f.namelist()) and set(files)==set(f.namelist()),'receipts')
        for key,digest in files.items():
            p=dst/key
            require(p.resolve().is_relative_to(dst.resolve()),'archive path')
            data=f.read(key)
            require(hashlib.sha256(data).hexdigest()==digest,'SHA-256')
            p.parent.mkdir(exist_ok=True,parents=True,mode=0o700)
            with p.open('xb') as out:
                out.write(data)
    for name in ['devrun','blindrun']:
        np.savez(dst/name/'rules/raw.npz')
    for a in ['teacher',load(R4/'selection.json')['winner']]:
        p=dst/'strictrun'/a/'raw.npz'
        with p.open('xb') as f:
            f.write((dst/'blindrun'/a/'raw.npz').read_bytes())


if __name__=='__main__':
    if sys.argv[1]=='unpack':
        unpack(Path(sys.argv[2]))
    elif sys.argv[1]=='archive':
        archive(Path(sys.argv[2]),Path(sys.argv[3]),R4)
    else:
        raise ValueError('unpack or archive')
