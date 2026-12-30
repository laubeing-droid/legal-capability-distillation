"""Local short-segment candidate CLI. Never returns text or approves release."""
import json
from pathlib import Path
import sys
from infer import infer_one
from teacher import sha,require


def main(arm,path):
    require(arm in {'mix','mask','tune','rows'},'unsupported arm')
    reference=Path(__file__).resolve().parent/'results'/arm/'manifest.json'
    require(sha(path/'manifest.json')==sha(reference),'untrusted manifest')
    x=sys.stdin.read(16385)
    require(len(x)<=16384,'split long source first')
    out=infer_one(path,path,x)
    return {k:out[k] for k in ('status','entities','original','disagreements')}


if __name__=='__main__':
    try:
        print(json.dumps(main(sys.argv[1],Path(sys.argv[2])),ensure_ascii=False))
    except Exception:
        print('{"status":"CLOSED_BLOCK","reason":"invalid_asset_input_or_runtime"}')
        sys.exit(2)
