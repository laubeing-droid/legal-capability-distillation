"""Reproject from one stable collection of private records, without model inference.
Run join.py TOKENIZER_PYTHON SNAPSHOTS B4_ROOT RUN_FOLDER. Output is a public commitment.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(root):
    files={}
    for f in sorted(root.rglob("*")):
        if f.is_symlink():
            raise ValueError("link in records")
        if f.is_file() and f.name!="stderr":
            files[f.relative_to(root).as_posix()]=sha(f.read_bytes())
    return sha(json.dumps(files,sort_keys=True,separators=(",",":")).encode()),files["report.json"]


def join(py,snaps,b4,folder):
    pre,report=fingerprint(folder)
    original=json.loads((folder/"report.json").read_bytes())
    typed="mode" in original
    if typed:
        label=original["mode"]+"1"
        revision=json.loads((HERE/"conditional.json").read_bytes())["rev"]
        tests=[("checked.json","comparison.py",[b4,folder])]
    else:
        versions=json.loads((HERE/"inventory.json").read_bytes())
        revision=original["revision"]
        label={versions[0]["revision"]:"q1",versions[1]["revision"]:"l1"}[revision]
        tests=[("cost.json","costs.py",[folder]),("recheck.jsonl","recheck.py",[b4,folder])]
    tests.append(("token.json","tokencheck.py",[sys.executable,snaps/revision,folder]))
    receipts={}
    for suffix,script,args in tests:
        exe=py if script=="tokencheck.py" else sys.executable
        data=subprocess.check_output([exe,"-IB",HERE/script,*args],
               env=dict(os.environ,TOKENIZERS_PARALLELISM="false",HF_HUB_OFFLINE="1"))
        receipt=label+"-"+suffix
        if (HERE/receipt).read_bytes()!=data or fingerprint(folder)!=(pre,report):
            raise ValueError("projection or raw run changed: "+receipt)
        receipts[receipt]=sha(data)
    return dict(run=label,revision=revision,report=report,records=pre,projections=receipts)


if __name__=="__main__":
    print(json.dumps(join(sys.argv[1],*map(Path,sys.argv[2:])),sort_keys=True))
