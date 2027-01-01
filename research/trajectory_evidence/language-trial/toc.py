"""Post-hoc administrative correction, separate from original receipts and from weights.
Use only complete terminal PDF lines that occur in this edition's front matter.
"""
from pathlib import Path
import hashlib
import re
import fitz

class Contents:
    def __init__(self,pdf,expected):
        if hashlib.sha256(Path(pdf).read_bytes()).hexdigest()!=expected:
            raise ValueError("source changed")
        with fitz.open(pdf) as doc:
            lines=[(p+1,s.strip()) for p,page in enumerate(doc) for s in page.get_text().splitlines()]
        starts=[i for i,(_,s) in enumerate(lines) if re.match(r"^第[一二三四五六七八九十百千万零〇]+条\s",s)]
        if len(starts)!=1260: raise ValueError("edition index")
        front=["".join(s.split()) for _,s in lines[:starts[0]]]
        entries=set(front[front.index("目录")+1:])
        entries.discard("")
        self.pages={}
        self.tails={}
        for i,a in enumerate(starts,1):
            b=starts[i] if i<len(starts) else len(lines)
            body=[(p,"".join(s.split())) for p,s in lines[a:b] if s]
            first=body[0][1]
            if "】" not in first: raise ValueError("header")
            whole="".join(s for p,s in body).split("】",1)[1]
            stop=len(body)
            while stop>1 and body[stop-1][1] in entries:
                stop-=1
            part="".join(s for p,s in body[:stop]).split("】",1)[1]
            if part!=whole:
                if not part.endswith("。"): raise ValueError("ambiguous ending")
                self.tails[i]=len(whole)-len(part)
            self.pages[i]=(lines[a][0],whole,part)

    def clean(self,result):
        p,whole,part=self.pages[result["article"]]
        if (p,whole)!=(result["page"],result["text"]):raise ValueError("receipt does not match PDF")
        return part
