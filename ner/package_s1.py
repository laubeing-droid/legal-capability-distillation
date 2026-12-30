"""Rebuild an offline research sidecar from the owner's tokenizer and a frozen S1."""
from pathlib import Path
import os
import shutil
import sys
import numpy as np
from export import graph
from infer import check_student
from teacher import require,sha,load,session,save,run

HERE=Path(__file__).resolve().parent
TOKENIZER={'vocab.txt','tokenizer_config.json','special_tokens_map.json'}


def build(root,arm,out):
    require(not out.exists() and root.resolve() not in out.resolve().parents,'new folder outside original required')
    # Only use file names enumerated here. No teacher model or tokenizer in research git.
    meta=load(arm/'manifest.json')
    ref=load(HERE/'results/probe.json')
    require(set(meta['files'])==TOKENIZER|{'s1.onnx'} and .2<=meta['tau_cal']<=20,'invalid manifest')
    for name in TOKENIZER:
        require(meta['files'][name]==ref['files'][name] and sha(root/name)==ref['files'][name]['sha256'],name)
    require(sha(arm/'weights.npz')==meta['weights_sha256'],'parameters')
    out.mkdir(mode=0o700)
    for name in TOKENIZER:
        shutil.copyfile(root/name,out/name)
    shutil.copyfile(arm/'manifest.json',out/'manifest.json')
    with np.load(arm/'weights.npz',allow_pickle=False) as w:
        graph(dict(w),out/'s1.onnx')
    path,_=check_student(out,out)
    s=session(path)
    require([x.name for x in s.get_inputs()]==['input_ids','attention_mask','token_type_ids'] and
            all(x.type=='tensor(int64)' for x in s.get_inputs()) and
            [(x.name,x.type,x.shape[-1]) for x in s.get_outputs()]==[('logits','tensor(float)',7)],'I/O contract')
    run(s,[[101,100,102],[101]+[100]*510+[102]])
    files={p.name:p.stat().st_size for p in out.iterdir()}
    print(meta['asset_id'],sum(files.values()),sha(path))
    return files


if __name__=='__main__':
    os.umask(0o077)
    build(*map(Path,sys.argv[1:]))
