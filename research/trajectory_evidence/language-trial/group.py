"""python3 -IB group.py B4_ROOT PRIVATE_NEW_JSON

Independent, post-selection Civil Code key. Never send this file of answers
to the selector. Counts concern a single edition and are not independent tests.
"""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from judge import SOURCE, HEADING, FIRST, ordinal, norm, require

DIGITS = r"[一二三四五六七八九十百千万零〇]+"
EXPLICIT = re.compile(r"本法第("+DIGITS+r")条")
ANY = re.compile(r"第("+DIGITS+r")条")
# Remove only a terminal block of standalone structural headings between laws.
DIVISION = re.compile(r"^(?:第"+DIGITS+r"(?:分编|编|章|节)[ \t]+[^\n]+|附[ \t]*则)[ \t]*$",re.M)
KNOWN = {FIRST,188}  # The earlier court matter used article 188. Its case ID is not an article.

def collect(pdf):
    raw=pdf.read_bytes()
    require(len(raw)==410475 and hashlib.sha256(raw).hexdigest()==SOURCE,"source_digest")
    pages=subprocess.run(["pdftotext","-enc","UTF-8","-layout","-","-"],input=raw,
                         capture_output=True,check=True,timeout=30).stdout.decode().split("\f")
    heads=[(p,m) for p,s in enumerate(pages) for m in HEADING.finditer(s)]
    require(len(heads)==1260 and all(ordinal(m[1])==i for i,(_,m) in enumerate(heads,1)),
            "source_index")
    articles={}
    spans=set()
    across=set()
    trimmed=set()
    for i,(p,m) in enumerate(heads,1):
        q,stop=(heads[i][0],heads[i][1].start()) if i<len(heads) else (p,len(pages[p]))
        if q!=p:
            across.add(i)
        pieces=[]
        ended=False
        for j in range(p,q+1):
            part=pages[j][m.end() if j==p else 0:stop if j==q else None]
            split=DIVISION.search(part)
            if split:
                require(not DIVISION.sub("",part[split.start():]).strip(),"unexpected_suffix")
                part=part[:split.start()]
                trimmed.add(i)
            if part.strip():
                require(not ended,"late_text")
                pieces.append(part)
                if j!=p:
                    spans.add(i)
            ended=ended or bool(split)
        text=norm("".join(pieces))
        require(text.endswith("。"),"body_not_closed")
        articles[i]=dict(article=i,page=p+1,text=text)
    return articles,spans,across,trimmed

def sizes(values):
    return {str(k):v for k,v in sorted(Counter(values).items())}

def components(edges):
    # Size in source tasks. Sharing either endpoint joins two tasks.
    groups={}
    for a,b in edges:
        aa=groups.get(a,{a})
        bb=groups.get(b,{b})
        together=aa|bb
        for node in together:
            groups[node]=together
    return Counter(min(groups[a]) for a,_ in edges)

def build(pdf):
    articles,spans,across,trimmed=collect(pdf)
    excluded=dict(previous_source=0,no_explicit_cite=0,multiple_articles=0,
                  self_reference=0,source_cross_page=0,target_cross_page=0)
    edges=[]
    repeated=0
    for i,a in articles.items():
        refs=EXPLICIT.findall(a["text"])
        # A second unprefixed article in a list or range is still a second target.
        if i in KNOWN:
            excluded["previous_source"]+=1
        elif not refs:
            excluded["no_explicit_cite"]+=1
        elif len(set(ANY.findall(a["text"])))!=1:
            excluded["multiple_articles"]+=1
        else:
            k=ordinal(refs[0])
            require(k in articles,"reference_range")
            if k==i:
                excluded["self_reference"]+=1
            elif i in spans:
                excluded["source_cross_page"]+=1
            elif k in spans:
                excluded["target_cross_page"]+=1
            else:
                edges.append((i,k))
                repeated+=int(len(refs)>1)
    require(len(edges)+sum(excluded.values())==len(articles),"denominator")
    targets=Counter(k for _,k in edges)
    shared=components(edges)
    seen={ordinal(x) for x in EXPLICIT.findall(articles[FIRST]["text"])}|KNOWN
    count=lambda s:sum(a in s or b in s for a,b in edges)
    counts=dict(total_articles=len(articles),excluded=excluded,pairs=len(edges),
                distinct_targets=len(targets),pairs_per_target_histogram=sizes(targets.values()),
                linked_groups=len(shared),pairs_per_linked_group_histogram=sizes(shared.values()),
                retained_repeated_explicit=repeated,previously_seen_target_pairs=sum(k in seen for _,k in edges),
                next_heading_other_page_pairs=count(across),division_suffix_removed_pairs=count(trimmed),
                either_boundary_difference_pairs=count(across|trimmed))
    return dict(counts=counts,cases=[[articles[a],articles[b]] for a,b in edges])

def main(root,dest):
    result=build(root/"data/official/code.pdf")
    os.umask(0o077)
    with dest.open("x",encoding="utf-8") as out:
        json.dump(result,out,ensure_ascii=False,sort_keys=True,separators=(",",":"))
        out.write("\n")
    print(json.dumps(result["counts"],sort_keys=True))

if __name__=="__main__":
    main(*(Path(p) for p in sys.argv[1:]))
