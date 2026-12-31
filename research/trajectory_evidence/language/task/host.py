"""Pinned read-only adapters, not product RPC names. No access to the answer key."""
import hashlib
import importlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unicodedata
from datetime import date

import fitz
from lxml import html

HOME = Path(__file__).resolve().parent
LOCK = HOME / "assets.sha256"
GOAL = ("依据最高人民法院指导性案例249号和文中所引法典，核对时效抗辩与提审裁定。"
        "列明履行期限届满、原债务重新确认、起诉和提审裁定日期，届满至起诉的自然日差，"
        "是否超过所引条款的最长年数。分开报告法院对普通时效中断和是否届满的认定、"
        "抗辩是否获支持、提审案号、撤销审级、是否发回和本裁定是否判给款项。仅供复核。")
SECTIONS = ("基本案情","裁判理由","裁判结果","相关法条")
ROLES = ("maturity","confirmed","filed","review_date","review_no","elapsed","article","years",
         "after","ordinary_interrupted","ordinary_unexpired","defence_sustained","vacated",
         "remand","money_awarded")
NAMES = {
    "read": ("按已授权案号阅读原文一个栏目。返回按出现次序列出的日期。", {"case":"integer","section":"string"}),
    "references": ("以read回执号提取成对引文。空列表不证明未引用。", {"source":"integer"}),
    "scan": ("以read回执号提取案号。", {"source":"integer"}),
    "locate": ("以references回执号和从0开始的项目索引定位法典条文。", {"source":"integer","index":"integer"}),
    "verify": ("以locate回执号核定位。spelling 为 literal 或 ordinal。", {"source":"integer","spelling":"string"}),
    "interval": ("按read回执号和两个从0开始的日期位置，计算自然日差和法条年数对应的周年日。law 为 verify 成功回执号。",
                 {"source":"integer","start":"integer","end":"integer","law":"integer"}),
    "submit": ("提交核对卡和支持证据。填写实际回执号。", {"card":"object","evidence":"object"}),
    "defer": ("缺少关键材料或无法判断时明确转人工。", {"reason":"string"}),
}
PROOF = ("facts","reasons","order","dockets","law","interval")
def obj(fields):
    return dict(type="object", properties=fields, required=list(fields), additionalProperties=False)

def schema():
    tools = []
    for name,(desc,fields) in NAMES.items():
        props = {k:dict(type=t) for k,t in fields.items()}
        if name=="read":
            props["section"]["enum"] = list(SECTIONS)
        if name=="verify":
            props["spelling"]["enum"] = ["literal","ordinal"]
        if name=="submit":
            card = {k:dict(type="string" if i<5 else "integer" if i<8 else "boolean")
                    for i,k in enumerate(ROLES)}
            card["vacated"] = dict(type="array",items=dict(type="integer"),uniqueItems=True)
            props = dict(card=obj(card),evidence=obj({k:dict(type="integer") for k in PROOF}))
        tools.append(dict(type="function",function=dict(name=name,description=desc,parameters=obj(props))))
    return dict(goal=GOAL,tools=tools,max_calls=18,case=249)

def wire(x):
    return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(",",":"),allow_nan=False).encode()

def sha(b):
    return hashlib.sha256(b).hexdigest()

def check(b, reason):
    if not b:
        raise ValueError(reason)

def dates(text):
    return [date(*map(int,m)).isoformat()
            for m in re.findall(r"([12][0-9]{3})年([0-9]{1,2})月([0-9]{1,2})日",text)]

def item(xs,i):
    check(type(i) is int and 0<=i<len(xs),"bad_index")
    return xs[i]

def numeral(s):
    digits = "零一二三四五六七八九"
    a=b=0
    for c in s:
        if c in digits:
            b=digits.index(c)
        else:
            a+=(b or 1)*{"十":10,"百":100,"千":1000}[c]
            b=0
    return a+b

def norm(s):
    return unicodedata.normalize("NFKC",s)

class Tools:
    def __init__(self,root,allowed):
        self.allowed=frozenset(allowed)
        self.rows=[]
        self.archive=tempfile.TemporaryDirectory()
        folder=Path(self.archive.name)
        # Admit only the original, digest-bound code. Do not import another
        # Python file from an unverified case directory.
        raw={}
        for line in LOCK.read_text().splitlines():
            key,name=line.split("  ",1)
            data=(root/name).read_bytes()
            check(sha(data)==key,"asset_digest")
            path=folder/name
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(data)
            raw[name]=data
        self.folder=folder
        self.scope=sha(wire([sha(LOCK.read_bytes()),sorted(self.allowed),GOAL,sha(Path(__file__).read_bytes())]))
        self.index=json.loads(raw["index.json"])
        self.bank=None
        self.node=subprocess.Popen(["node","bridge.mjs"],cwd=folder,stdin=-1,stdout=-1,
                                   env={"PATH":os.environ["PATH"],"TZ":"UTC","LANG":"C.UTF-8"})
        sys.path.insert(0,str(folder/"data"))
        try:
            module=importlib.import_module("compiler_core.deadlines")
            check(Path(module.__file__).resolve().is_relative_to(folder),"import_scope")
            self.shift=module.calendar_shift
        finally:
            sys.path.pop(0)

    def close(self):
        self.node.stdin.close()
        check(self.node.wait(timeout=15)==0,"bridge_exit")
        self.archive.cleanup()

    def invoke(self,op,p):
        self.node.stdin.write(wire(dict(op=op,p=p))+b"\n")
        self.node.stdin.flush()
        result=json.loads(self.node.stdout.readline())
        check("result" in result,"upstream_error")
        return result["result"]

    def case(self,no,section):
        check(no==249 and section in SECTIONS,"not_authorized")
        [entry]=[i for i in self.index if i["no"]==no]
        file=self.folder/"data/cases"/(sha(entry["url"].encode())[:16]+".html")
        raw=file.read_bytes()
        doc=html.fromstring(raw.decode("utf8"))
        ls=["".join(i.text_content().split()) for i in doc.xpath('//div[@class="txt_txt"]/p')]
        check(f"指导性案例{no}号" in ls and ls.count(section)==1,"section_identity")
        at=ls.index(section)+1
        stop=next((i for i in range(at,len(ls)) if ls[i] in SECTIONS),len(ls))
        text="".join(ls[at:stop])
        check(bool(text),"missing_section")
        return dict(section=section,text=text,dates=dates(text),origin=sha(raw),url=entry["url"])

    def statute(self,i):
        pdf=self.folder/"data/official/code.pdf"
        if self.bank is None:
            with fitz.open(pdf) as doc:
                lines=[(p+1,s.strip()) for p,page in enumerate(doc) for s in page.get_text().splitlines()]
            starts=[j for j,(_,s) in enumerate(lines) if re.match(r"^第[一二三四五六七八九十百千万零〇]+条\s",s)]
            check(len(starts)==1260,"unrecognized_statute")
            self.bank=(lines,starts)
        lines,starts=self.bank
        left=item(starts,i-1)
        right=starts[i] if i<len(starts) else len(lines)
        p,text=lines[left]
        label=text.split()[0]
        check(numeral(label[1:-1])==i,"cross_reference")
        return dict(index=i,text="".join(s for _,s in lines[left:right]),page=p,
                    label=label,hash=sha(pdf.read_bytes()))

    def parent(self,i,name):
        check(type(i) is int and i>0,"receipt_id")
        r=item(self.rows,i-1)
        check(r["call"]["name"]==name and r["status"]=="ok" and r["scope"]==self.scope,"parent")
        return r["result"]

    def dispatch(self,name,p):
        check(name in self.allowed,"permission")
        fields=NAMES[name][1]
        check(set(fields)==set(p),"fields")
        for f,k in fields.items():
            check(type(p[f]) is {"string":str,"integer":int,"object":dict}[k],"type")
        if name=="read":
            return self.case(p["case"],p["section"])
        if name in ("scan","references"):
            txt=self.parent(p["source"],"read")["text"]
            return self.invoke(name,dict(text=txt))
        if name=="locate":
            r=item(self.parent(p["source"],"references"),p["index"])
            check(r["law"]=="中华人民共和国民法典" and type(r["index"]) is int,"scope")
            return dict(ref=r,page=self.statute(r["index"]))
        if name=="verify":
            record=self.parent(p["source"],"locate")
            r,page=record["ref"],record["page"]
            check(p["spelling"] in ("literal","ordinal"),"mode")
            target=r["article"] if p["spelling"]=="literal" else page["label"]
            ans=self.invoke("verify",dict(ref=dict(lawName=r["law"],article=target,index=r["index"]),page=page))
            check(ans.get("status")=="ok" and ans.get("sourceRef")==page["hash"]
                  and ans.get("articles")==[page] and ans.get("gate")=="text_location_only","not_located")
            return ans
        if name=="interval":
            times=self.parent(p["source"],"read")["dates"]
            begin,finish=[item(times,p[f]) for f in ("start","end")]
            check(begin<finish,"date_order")
            [page]=self.parent(p["law"],"verify")["articles"]
            # One explicit threshold, never infer interruption from a day count.
            hits=re.findall(r"超过([一二三四五六七八九十百]+)年",page["text"])
            check(len(hits)==1,"ambiguous_period")
            years=numeral(hits[0])
            anniversary=self.shift(date.fromisoformat(begin),years,"years").isoformat()
            elapsed=self.invoke("date",dict(start_date=begin,end_date=finish))
            return dict(start=begin,end=finish,years=years,anniversary=anniversary,
                        after=finish>anniversary,elapsed=elapsed)
        if name=="defer":
            return dict(terminal="review")
        if name=="submit":
            proof=p["evidence"]
            check(set(proof)==set(PROOF),"evidence")
            for role,label in zip(PROOF,["基本案情","裁判理由","裁判结果"]):
                check(self.parent(proof[role],"read")["section"]==label,"source_role")
            def linked(role,tool,field,parent):
                self.parent(proof[role],tool)
                check(self.rows[proof[role]-1]["call"]["arguments"][field]==proof[parent],"wrong_link")
            linked("interval","interval","source","facts")
            linked("interval","interval","law","law")
            linked("dockets","scan","source","order")
            self.parent(proof["law"],"verify")
            return dict(terminal="submitted")
        raise ValueError("unknown")

    def act(self,call):
        check(len(self.rows)<18,"budget")
        code="ok"
        try:
            check(type(call) is dict and set(call)=={"name","arguments"} and
                  type(call["name"]) is str and type(call["arguments"]) is dict,"schema")
            check(call["name"] in NAMES,"unknown")
            value=self.dispatch(call["name"],call["arguments"])
            if value==[]:
                code="empty"
        except (ValueError,KeyError,IndexError,TypeError) as exc:
            code="rejected"
            label=str(exc)
            value=dict(reason=label if re.fullmatch("[a-z_]+",label) else "invalid")
        prev=self.rows[-1]["digest"] if self.rows else self.scope
        row=dict(id=len(self.rows)+1,scope=self.scope,previous=prev,call=call,status=code,result=value)
        row["digest"]=sha(wire(row))
        self.rows.append(row)
        return row
