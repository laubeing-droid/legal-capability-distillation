"""Offline capture for the pinned stock Qwen3.5 teacher. Never dispatches tools."""
from argparse import ArgumentParser
import hashlib
import json
import os
from pathlib import Path
import resource
import sys
import time

ROOT = Path(__file__).resolve().parent
SPEC = json.loads((ROOT/'assets.json').read_bytes())['vl']


def digest(file):
    with file.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def check_assets(snapshot):
    checked = {}
    for name,meta in SPEC['files'].items():
        file = snapshot/name
        if not file.is_file():
            status = 'missing'
        elif file.stat().st_size!=meta['bytes']:
            status = 'size'
        elif digest(file)!=meta['sha256']:
            status = 'hash'
        else:
            status = 'verified'
        checked[name] = status
    return checked


def read_request(raw):
    r = json.loads(raw)
    if set(r) != {'messages','tools'} or not isinstance(r['tools'],list) or not r['tools']:
        raise ValueError('supply only the observed conversation and actual tool declarations')
    m = r['messages']
    if not isinstance(m,list) or not m or m[-1]['role'] not in ('tool','user'):
        raise ValueError('last observation must be user or tool')
    if any(x['role'] not in ('system','user','assistant','tool') or
           not isinstance(x.get('content',''),str) or
           set(x)-{'role','content','tool_calls','tool_call_id','name'} for x in m):
        raise ValueError('text messages with past tool calls and receipts only')
    if any(t.get('type')!='function' or not t['function']['name'] or
           not isinstance(t['function']['parameters'],dict) for t in r['tools']):
        raise ValueError('function schema')
    return r


def encode(x):
    return json.dumps(x,ensure_ascii=False,separators=(',',':'),allow_nan=False)


def capture(snapshot,source,out,limit,threads):
    os.environ.update(HF_HUB_OFFLINE='1',TRANSFORMERS_OFFLINE='1',
                      HF_HUB_DISABLE_TELEMETRY='1',TOKENIZERS_PARALLELISM='false')
    import torch
    import transformers
    from transformers import AutoProcessor,Qwen3_5ForConditionalGeneration
    torch.set_num_threads(threads)
    torch.set_num_interop_threads(1)
    tic = time.monotonic()
    # Pin the files the loader can see. Ignore other local configs, adapters or Python.
    local = out/'snapshot'
    local.mkdir(mode=0o700)
    for name in SPEC['files']:
        (local/name).symlink_to((snapshot/name).resolve(strict=True))
    proc = AutoProcessor.from_pretrained(local,local_files_only=True,trust_remote_code=False)
    model = Qwen3_5ForConditionalGeneration.from_pretrained(
        local,dtype=torch.bfloat16,attn_implementation='sdpa',local_files_only=True).eval()
    tok = proc.tokenizer
    meta = dict(source_sha256=digest(source),teacher=SPEC,torch=torch.__version__,
                transformers=transformers.__version__,device='cpu',threads=threads,
                max_new_tokens=limit,load_s=time.monotonic()-tic,script_sha256=digest(Path(__file__)))
    (out/'meta.json').write_text(encode(meta))
    n = 0
    with source.open('rb') as cases, (out/'private.jsonl').open('x') as log:
        for line in cases:
            r = read_request(line)
            t,c = time.monotonic(),time.process_time()
            prompt = proc.apply_chat_template(r['messages'],tools=r['tools'],tokenize=False,
                                              add_generation_prompt=True,enable_thinking=False)
            inp = tok(prompt,add_special_tokens=False,return_tensors='pt')
            with torch.inference_mode():
                y = model.generate(**inp,do_sample=False,num_beams=1,max_new_tokens=limit,
                                   output_logits=True,return_dict_in_generate=True,use_cache=True)
            took = time.monotonic()-t
            ids = y.sequences[0,inp.input_ids.shape[-1]:].tolist()
            details = []
            for token,z in zip(ids,y.logits,strict=True):
                scores = z[0].float()
                values,ix = scores.topk(8)
                lse = torch.logsumexp(scores,dim=0)
                details.append(dict(token=token,logit=float(scores[token]),logsumexp=float(lse),
                                    top_ids=ix.tolist(),top_logits=values.tolist()))
            log.write(encode(dict(row=n,input_sha256=hashlib.sha256(line).hexdigest(),
                                  prompt_sha256=hashlib.sha256(prompt.encode()).hexdigest(),
                                  prompt_ids=inp.input_ids[0].tolist(),tokens=details,
                                  raw=tok.decode(ids,skip_special_tokens=False),
                                  at_limit=len(ids)==limit,generate_with_prompt_s=took,
                                  cpu_with_scoring_s=time.process_time()-c,
                                  rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))+'\n')
            log.flush()
            n += 1
    if not n or digest(source)!=meta['source_sha256'] or set(check_assets(local).values())!={'verified'}:
        raise ValueError('empty or changed source')
    (out/'complete.json').write_text(encode(dict(rows=n,private_sha256=digest(out/'private.jsonl'))))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('snapshot',type=Path)
    parser.add_argument('--input',type=Path)
    parser.add_argument('--out',type=Path)
    parser.add_argument('--limit',type=int,default=256)
    parser.add_argument('--threads',type=int,default=4)
    args = parser.parse_args()
    statuses = check_assets(args.snapshot)
    print(encode(statuses))
    if set(statuses.values())!={'verified'}:
        sys.exit(2)
    if args.input is None and args.out is None:
        return
    if not args.input or not args.out or args.limit<1 or args.threads<1:
        parser.error('supply --input and --out, with positive limits')
    if (ROOT.parent/'.git').exists() and args.out.resolve().is_relative_to(ROOT.parent):
        parser.error('private output must be outside the repository')
    os.umask(0o077)
    args.out.mkdir(mode=0o700)
    capture(args.snapshot,args.input,args.out,args.limit,args.threads)


if __name__=='__main__':
    main()
