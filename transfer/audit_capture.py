"""Check local transcript continuity. Never dispatch or certify host execution."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import sys

from capture import SPEC, check_assets, digest, read_request


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False, separators=(',', ':'))


def object_unique(pairs):
    result = {}
    for k, v in pairs:
        require(k not in result, 'duplicate field')
        result[k] = v
    return result


def strict(raw):
    return json.loads(raw, object_pairs_hook=object_unique)


def fields(call):
    fn = call['function']
    args = fn['arguments']
    if isinstance(args, str):
        args = strict(args)
    require(isinstance(args, dict) and isinstance(fn['name'], str), 'invalid tool arguments')
    return fn['name'], canonical(args)


def link(previous, output, current, tokenizer):
    """Compare one full observed prefix with the next. No fallback parser or fuzzy matching."""
    old, new = previous['messages'], current['messages']
    if len(new)<=len(old) or canonical(new[:len(old)])!=canonical(old):
        return 'prefix_changed'
    if output['at_limit']:
        return 'generation_limit'
    tail = new[len(old):]
    if tail[0]['role']!='assistant' or not tail[0].get('tool_calls'):
        return 'no_action_bundle'
    if not getattr(tokenizer,'response_schema',None):
        return 'no_official_response_schema'
    try:
        decoded = tokenizer.parse_response(output['raw'])
        expected = [fields(c) for c in decoded['tool_calls']]
    except Exception:
        return 'official_parser_unresolved'
    host = tail[0]['tool_calls']
    try:
        if expected != [fields(c) for c in host]:
            return 'tool_or_argument_mismatch'
        permitted = {t['function']['name'] for t in previous['tools']}
        if any(name not in permitted for name,_ in expected):
            return 'tool_not_offered'
        ids = [c['id'] for c in host]
        if not all(isinstance(i,str) and i for i in ids) or len(set(ids))!=len(ids):
            return 'ambiguous_call_id'
        # For parallel calls receipt order is unconstrained, ID binding is mandatory.
        receipts = tail[1:]
        if any(r['role']!='tool' for r in receipts):
            return 'extra_intervening_message'
        if Counter(ids)!=Counter(r['tool_call_id'] for r in receipts):
            return 'receipt_ids_mismatch'
        by_id = dict(zip(ids,expected,strict=True))
        if any('name' in r and r['name']!=by_id[r['tool_call_id']][0] for r in receipts):
            return 'receipt_name_mismatch'
    except (KeyError,TypeError,ValueError):
        return 'host_structure_unresolved'
    return 'prefix_linked'


def inspect_run(root):
    os.environ.update(HF_HUB_OFFLINE='1',TRANSFORMERS_OFFLINE='1',HF_HUB_DISABLE_TELEMETRY='1')
    require((root/'complete.json').is_file(),'incomplete capture')
    seal = strict((root/'complete.json').read_bytes())
    for file,field in [('inputs.jsonl','inputs'),('private.jsonl','private'),('meta.json','meta')]:
        require(digest(root/file)==seal[field+'_sha256'],file+' mismatch')
    meta = strict((root/'meta.json').read_bytes())
    require(meta['teacher']==SPEC and meta['mode']=='stream','not the pinned live stream')
    require(set(check_assets(root/'snapshot').values())=={'verified'},'local snapshot mismatch')
    from transformers import AutoProcessor
    proc = AutoProcessor.from_pretrained(root/'snapshot',local_files_only=True,trust_remote_code=False)
    tok = proc.tokenizer
    status = []
    last = None
    count = 0
    with (root/'inputs.jsonl').open('rb') as cases,(root/'private.jsonl').open('rb') as observed:
        for raw,record in zip(cases,observed,strict=True):
            strict(raw)
            req,r = read_request(raw),strict(record)
            require(r['row']==count and sha(raw)==r['input_sha256'],'input identity')
            prompt = proc.apply_chat_template(req['messages'],tools=req['tools'],tokenize=False,
                                              add_generation_prompt=True,enable_thinking=False)
            require(sha(prompt.encode())==r['prompt_sha256'],'prompt identity')
            require(tok(prompt,add_special_tokens=False).input_ids==r['prompt_ids'],'tokenization')
            ids = [t['token'] for t in r['tokens']]
            require(ids and len(ids)<=meta['max_new_tokens'],'invalid generation length')
            require((len(ids)==meta['max_new_tokens'])==r['at_limit'],'generation limit')
            require(tok.decode(ids,skip_special_tokens=False)==r['raw'] and
                    sha(r['raw'].encode())==r['output_sha256'],'raw response')
            file = root/('%06d.f32'%count)
            require(file.name==r['activation_file'] and not file.is_symlink(),'activation path')
            width = meta['head_shape'][1]
            require(r['activation_shape']==[len(ids),width] and file.stat().st_size==4*len(ids)*width
                    and digest(file)==r['activation_sha256'],'activation mismatch')
            if last is not None:
                status.append(link(*last,req,tok))
            last = req,r
            count += 1
    require(count==seal['rows'] and count>0,'row count')
    return dict(rows=count,transitions=status,last_response_at_limit=last[1]['at_limit'],
                archive_sha256=digest(root/'complete.json'),host_execution_verified=False,
                business_outcome_verified=False)


if __name__=='__main__':
    try:
        print(json.dumps(inspect_run(Path(sys.argv[1])),sort_keys=True))
    except Exception as exc:
        # Do not expose sensitive record fragments through parser or loader exceptions.
        print('capture audit failed: '+type(exc).__name__,file=sys.stderr)
        sys.exit(2)
