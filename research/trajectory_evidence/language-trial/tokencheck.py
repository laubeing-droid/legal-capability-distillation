"""Offline tokenizer-only verification (no inference). Input and output are private.
Usage in tokenizer environment: tokencheck.py SYSTEM_PYTHON SNAPSHOT RUN_FOLDER
"""
import hashlib,json,sys,subprocess as sp
from pathlib import Path
from jinja2.sandbox import ImmutableSandboxedEnvironment
from tokenizers import Tokenizer
here=Path(__file__).resolve().parent
def need(test,why):
    if not test:raise ValueError(why)
def read(f):return json.loads(f.read_bytes())
def sha(x):return hashlib.sha256(x).hexdigest()

def tokenizer(folder):
    f=folder/"tokenizer.json"
    need(sha(f.read_bytes())=="aeb13307a71acd8fe81861d94ad54ab689df773318809eed3cbe794b4492dae4","tokenizer")
    jinja=folder/"chat_template.jinja"
    template=jinja.read_text() if jinja.exists() else read(folder/"tokenizer_config.json")["chat_template"]
    need(sha(template.encode())=="a55ee1b1660128b7098723e0abcd92caa0788061051c62d51cbe87d9cf1974d8","template")
    env=ImmutableSandboxedEnvironment(trim_blocks=True,lstrip_blocks=True)
    env.filters["tojson"]=lambda x:json.dumps(x,ensure_ascii=False)
    templ=env.from_string(template)
    return Tokenizer.from_file(str(f)),templ

def dialogs(py):
    code='import sys;sys.path.insert(0,sys.argv[1]);import world as w;print(w.wire({k:w.job(k)[:2] for k in w.POLICY["order"]}).decode())'
    return json.loads(sp.check_output([py,"-IB","-c",code,here]))

def walk(tok,tpl,dialogs,key,root):
    goal,tools=dialogs[key]
    rec=read(root/key/"private.json")
    score=read(root/key/"score.json")
    msg=[dict(role="system",content=read(here/"policy.json")["system"]),dict(role="user",content=goal)]
    prefix=[]
    generated=matched=0
    for i in range(score["turns"]):
        item=read(root/key/("turn-%d.json"%(i+1)))
        text=tpl.render(messages=msg,tools=tools,enable_thinking=False,add_generation_prompt=True)
        ids=tok.encode(text,add_special_tokens=False).ids
        need(len(ids)==item["n"] and sha(json.dumps(ids,separators=(",",":")).encode())==item["input_sha"],"actual input")
        k=0
        for a,b in zip(ids[:-1],prefix):
            if a!=b:break
            k+=1
        need(k==item["cached"] and len(prefix)-k==item["discarded"],"cache identity")
        wins=[x[2] for x in item["steps"]]
        prefix=ids+wins[:-1] if wins else prefix[:k]
        if wins and wins[-1] in (151643,151645):wins.pop()
        raw=tok.decode(wins,skip_special_tokens=False)
        need(raw==item["text"],"wrong token trace")
        generated+=len(wins)
        matched+=k
        if i<len(rec["rows"]):
            row=rec["rows"][i]
            res=row["result"]
            if key!="known249" and row["status"]=="ok":
                res={k:v for k,v in res.items() if k!="sha256"}
            view=json.dumps(dict(result=res,status=row["status"],id=row["id"]),sort_keys=True,ensure_ascii=False,separators=(",",":"))
            msg.extend([dict(role="assistant",content=raw),dict(role="tool",content=view)])
    return dict(key=key,turns=score["turns"],matched_cache=matched,decoded_non_eos=generated)

def typed(tok,tpl,dialogs,mode,key,root):
    conf=read(here/"conditional.json")
    goal,tools=dialogs[key if key!="reverse" else "formal"]
    record=read(root/(key+".json"))
    hist=[dict(role="system",content=conf["requirements"]),dict(role="user",content=goal)]
    if key!="no_call":hist[-1]["content"]+="\n"+conf["focus"]
    prev=[]
    branches=0
    rows=0
    for item in record["steps"]:
        message=tpl.render(messages=hist,tools=tools,enable_thinking=False,add_generation_prompt=True)
        ids=tok.encode(message,add_special_tokens=False).ids
        common=0
        for a,b in zip(ids[:-1],prev):
            if a!=b:break
            common+=1
        need(len(prev)-common==item["dropped_cache"],"wrong crop")
        emitted=item["emitted"]
        need(tok.decode(emitted,skip_special_tokens=False)==item["raw"],"wrong spelling")
        # Reconstruct complete branch support from a flat list, independently of trie execution.
        options=LANG
        points=[]
        for j,win in enumerate(emitted):
            choices=sorted({x[j] for x in options if len(x)>j})
            need(win in choices,"not allowed")
            if len(choices)>1:points.append((j,choices))
            options=[x for x in options if len(x)>j and x[j]==win]
        need(options==[emitted],"ambiguous or partial")
        for evt,(j,choices) in zip(item["trace"],points,strict=True):
            expected=ids+emitted[:j]
            need(evt["branch"]==j and evt["ids"]==choices and evt["winner"]==emitted[j],"wrong menu")
            need(evt["prefix"]==common and evt["new"]==len(expected)-common,"rows")
            need(evt["prompt_sha"]==sha(json.dumps(expected).encode()),"history")
            prev=expected
            rows+=evt["new"]
            common=len(expected)
            branches+=1
        if item["call"] is not None:
            row=item["row"]
            body={k:v for k,v in row["result"].items() if k!="sha256"}
            view=json.dumps(dict(status=row["status"],result=body,id=row["id"]),ensure_ascii=False,sort_keys=True,separators=(",",":"))
            if row["status"]=="ok":view+="\n"+conf["follow"]
            hist.extend([dict(role="assistant",content=item["raw"]),dict(role="tool",content=view)])
    return dict(key=key,branches=branches,executed_rows=rows)

if __name__=="__main__":
    py,folder,root=sys.argv[1:]
    folder,root=Path(folder),Path(root)
    tok,tpl=tokenizer(folder)
    inputs=dialogs(py)
    r=read(root/"report.json")
    if "mode" not in r:
        need(folder.name==r["revision"],"wrong revision")
        out=[walk(tok,tpl,inputs,k,root) for k in read(here/"policy.json")["order"]]
    else:
        config=read(here/"conditional.json")
        need(folder.name==config["rev"],"wrong revision")
        LANG=[tok.encode("收到",add_special_tokens=False).ids]
        for fn in inputs["formal"][1]:
            for i in range(1,1261):
                data={"name":fn["function"]["name"],"arguments":{"article":i}}
                text="<tool_call>\n"+json.dumps(data,ensure_ascii=False)+"\n</tool_call>"
                LANG.append(tok.encode(text,add_special_tokens=False).ids)
        out=[typed(tok,tpl,inputs,r["mode"],k,root) for k in config["order"]]
    print(json.dumps(out,sort_keys=True))
