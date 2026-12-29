"""Offline capture for the pinned stock Qwen3.5 teacher. Never dispatches tools."""
from argparse import ArgumentParser
from contextlib import nullcontext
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
           not (isinstance(x.get('content'),str) or
                (x['role']=='assistant' and x.get('tool_calls') and x.get('content') is None)) or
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
    head = model.get_output_embeddings()
    if head is None or head.weight.ndim != 2:
        raise ValueError('unrecognized teacher head')
    states = []

    def collect(module, args):
        # One last-position vector per forward step, before the vocabulary head.
        states.append(args[0][0,-1].detach().float().clone())

    hook = head.register_forward_pre_hook(collect)
    meta = dict(mode='batch' if source else 'stream',source_sha256=digest(source) if source else None,teacher=SPEC,
                head_shape=list(head.weight.shape),head_dtype=str(head.weight.dtype),
                tied=head.weight.data_ptr()==model.get_input_embeddings().weight.data_ptr(),
                torch=torch.__version__,
                transformers=transformers.__version__,device='cpu',threads=threads,
                max_new_tokens=limit,load_s=time.monotonic()-tic,script_sha256=digest(Path(__file__)))
    (out/'meta.json').write_text(encode(meta))
    n = 0
    stream = source.open('rb') if source else nullcontext(sys.stdin.buffer)
    with stream as cases, (out/'private.jsonl').open('x') as log, (out/'inputs.jsonl').open('xb') as seen:
        for line in cases:
            r = read_request(line)
            seen.write(line)
            seen.flush()
            states.clear()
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
            if len(states)!=len(ids) or not states:
                raise ValueError('unmatched head activations')
            hidden = torch.stack(states).contiguous().numpy().astype('<f4',copy=False)
            state_file = out/('%06d.f32'%n)
            with state_file.open('xb') as data:
                data.write(hidden.tobytes())
            for token,z,h in zip(ids,y.logits,states,strict=True):
                scores = z[0].float()
                values,ix = scores.topk(8)
                lse = torch.logsumexp(scores,dim=0)
                subset = torch.cat([ix,ix.new_tensor([token])])
                with torch.inference_mode():
                    bias = head.bias[subset].float() if head.bias is not None else None
                    reconstructed = torch.nn.functional.linear(h,head.weight[subset].float(),bias)
                    delta = float((reconstructed-scores[subset]).abs().max())
                details.append(dict(token=token,logit=float(scores[token]),logsumexp=float(lse),
                                    direct_fp32_logits=reconstructed.tolist(),max_head_error=delta,
                                    top_ids=ix.tolist(),top_logits=values.tolist()))
            decoded = tok.decode(ids,skip_special_tokens=False)
            identity = dict(row=n,input_sha256=hashlib.sha256(line).hexdigest(),
                            output_sha256=hashlib.sha256(decoded.encode()).hexdigest())
            log.write(encode(dict(**identity,
                                  prompt_sha256=hashlib.sha256(prompt.encode()).hexdigest(),
                                  activation_file=state_file.name,activation_sha256=digest(state_file),
                                  activation_shape=list(hidden.shape),prompt_ids=inp.input_ids[0].tolist(),
                                  tokens=details,
                                  raw=decoded,
                                  at_limit=len(ids)==limit,generate_with_prompt_s=took,
                                  cpu_with_scoring_s=time.process_time()-c,
                                  rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))+'\n')
            log.flush()
            if source is None:
                # The host owns parsing, permission, idempotency and actual dispatch.
                print(encode(dict(**identity,raw=decoded,
                                  at_limit=len(ids)==limit)),flush=True)
            n += 1
            del y
    hook.remove()
    if not n or (source and digest(out/'inputs.jsonl')!=meta['source_sha256']) or set(check_assets(local).values())!={'verified'}:
        raise ValueError('empty or changed source')
    (out/'complete.json').write_text(encode(dict(rows=n,meta_sha256=digest(out/'meta.json'),
                                                 inputs_sha256=digest(out/'inputs.jsonl'),
                                                 private_sha256=digest(out/'private.jsonl'))))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('snapshot',type=Path)
    incoming = parser.add_mutually_exclusive_group()
    incoming.add_argument('--input',type=Path)
    incoming.add_argument('--stream',action='store_true')
    parser.add_argument('--out',type=Path)
    parser.add_argument('--limit',type=int,default=256)
    parser.add_argument('--threads',type=int,default=4)
    args = parser.parse_args()
    statuses = check_assets(args.snapshot)
    print(encode(statuses),file=sys.stderr if args.stream else sys.stdout)
    if set(statuses.values())!={'verified'}:
        sys.exit(2)
    if not args.stream and args.input is None and args.out is None:
        return
    if not (args.input or args.stream) or not args.out or args.limit<1 or args.threads<1:
        parser.error('supply --input or --stream and --out, with positive limits')
    if (ROOT.parent/'.git').exists() and args.out.resolve().is_relative_to(ROOT.parent):
        parser.error('private output must be outside the repository')
    os.umask(0o077)
    args.out.mkdir(mode=0o700)
    capture(args.snapshot,args.input,args.out,args.limit,args.threads)


if __name__=='__main__':
    main()
