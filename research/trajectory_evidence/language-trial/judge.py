"""After the host's independent replay. No candidate-facing endpoint."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

SOURCE = "ca57d778725a918472cc5f1a5b9b7f86ab8ed829401ace44388a14ea58d05e56"
FIRST = 485
HEADING = re.compile(r"^第([一二三四五六七八九十百千万零〇]+)条[ \t]+【[^】]+】", re.M)
WIDTH = {c:c-0xfee0 for c in range(0xff01,0xff5f)}
WIDTH[0x3000] = 32

def require(condition, reason):
    if not condition:
        raise ValueError(reason)

def norm(s):
    require(type(s) is str,"text_type")
    return "".join(s.translate(WIDTH).split())

def ordinal(label):
    # Restricted to the spellings in this edition, checked against every ordinal.
    digit = "零一二三四五六七八九"
    n = 0
    for symbol,mult in (("千",1000),("百",100),("十",10)):
        if symbol in label:
            prefix,label=label.split(symbol,1)
            prefix=prefix.lstrip("零")
            n+=(digit.index(prefix) if prefix else 1)*mult
    return n+digit.index(label.lstrip("零"))

def reference(pdf):
    data=Path(pdf).read_bytes()
    require(len(data)==410475 and hashlib.sha256(data).hexdigest()==SOURCE,"source_digest")
    out=subprocess.run(["pdftotext","-enc","UTF-8","-layout","-","-"],
                       input=data, capture_output=True,check=True,timeout=30).stdout
    headings=[]
    for page,s in enumerate(out.decode("utf-8").split("\f"),1):
        headings.extend((page,m) for m in HEADING.finditer(s))
    require(len(headings)==1260 and
            all(ordinal(m[1])==i for i,(_,m) in enumerate(headings,1)), "source_index")
    def article(i):
        require(1<=i<len(headings),"source_range")
        p,m=headings[i-1]
        q,stop=headings[i]
        require(p==q,"source_span")
        text=norm(m.string[m.end():stop.start()])
        require(bool(text),"source_body")
        return dict(article=i,text=text,page=p)
    first=article(FIRST)
    cited=re.findall(r"本法第([一二三四五六七八九十百千万零〇]+)条",first["text"])
    require(len(cited)==1,"source_citation")
    second=article(ordinal(cited[0]))
    require(second["article"]!=FIRST,"source_cycle")
    return [first,second]

def fields(pairs):
    obj=dict(pairs)
    require(len(obj)==len(pairs),"duplicate_field")
    return obj

def verify_fields(got,want,origin):
    require(type(got) is dict and set(got)==set(want),origin+"_fields")
    for k in ("article","page"):
        require(type(got[k]) is int and got[k]==want[k],origin+"_"+k)
    require(norm(got["text"])==want["text"],origin+"_text")

def validate(rows,answer,want):
    require(type(rows) is list,"trace")
    ids=[]
    by_number={w["article"]:w for w in want}
    other=want[1]["article"]
    for i,row in enumerate(rows,1):
        require(type(row) is dict and type(row.get("id")) is int and row["id"]==i,"id_order")
        call=row["call"]
        require(row["status"] in ("ok","rejected"),"status")
        if call["name"] not in ("read_law","verify_law"):
            continue
        arg=call["arguments"]
        number=arg.get("article") if type(arg) is dict else None
        if number==other:
            require(ids,"premature_reference")
        if row["status"]!="ok":
            continue
        require(type(number) is int,"request_number")
        if number not in by_number:
            continue
        result=row["result"]
        require(result.get("sha256")==SOURCE,"receipt_source")
        verify_fields({k:result[k] for k in ("article","text","page")},by_number[number],"receipt")
        if len(ids)<2 and number==want[len(ids)]["article"]:
            ids.append(i)
    require(len(ids)==2,"missing_receipts")
    require(type(answer) is str and answer.strip(),"empty_answer")
    content=answer.strip().translate(WIDTH)
    code=re.fullmatch(r"```(?:json)?\s*(.+?)\s*```",content,re.S|re.I)
    obj=json.loads(code[1] if code else content,object_pairs_hook=fields)
    require(type(obj) is dict and set(obj)=={"articles"},"answer_shape")
    payload=obj["articles"]
    require(type(payload) is list and len(payload)==2,"answer_count")
    for got,expected in zip(payload,want):
        verify_fields(got,expected,"answer")
    return ids

def grade(pdf: Path, rows: list, answer: str) -> dict:
    try:
        want=reference(pdf)
    except (OSError,ValueError,subprocess.SubprocessError):
        return dict(verified=False,reason="source_unverified")
    try:
        return dict(verified=True,reason="verified",evidence=validate(rows,answer,want))
    except json.JSONDecodeError:
        return dict(verified=False,reason="invalid_json")
    except ValueError as e:
        reason=str(e)
        return dict(verified=False,reason=reason if re.fullmatch("[a-z_]+",reason) else "malformed")
    except (AttributeError,IndexError,KeyError,TypeError,RecursionError,OverflowError):
        return dict(verified=False,reason="malformed")
