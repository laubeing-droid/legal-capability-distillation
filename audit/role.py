"""N. Independent pre-committed review. Read only after execution."""
from decimal import Decimal
from functools import lru_cache
from hashlib import sha256
import json, os
from pathlib import Path
from docx import Document
from lxml import html
from .check import fold, SECTIONS
from .fee import expected_total

SEAL='f47b1bdff56e7c339fc1f9b3bdb52b3157bd90a705669ffab871ad25f30a0bc9'

@lru_cache(None)
def evidence():
    raw=Path(os.getenv('B6_EVIDENCE','/workspace/b6-judge/labels.json')).read_bytes()
    if sha256(raw).hexdigest()!=SEAL:
        raise ValueError('invalid independent ledger')
    return {r['source_sha']:r for r in json.loads(raw)}

def expected(job,work):
    row,=[r for r in json.loads((work/'index.json').read_bytes()) if r['title']==job['title']]
    path=work/'data/cases'/(sha256(row['url'].encode()).hexdigest()[:16]+'.html')
    raw=path.read_bytes()
    key=sha256(raw).hexdigest()
    label=evidence()[key]
    if label['role']!=job['role']:
        raise ValueError('different question')
    div,=html.fromstring(raw.decode()).xpath('//div[contains(@class,"txt_txt")]')
    lines=[fold(x) for x in div.itertext() if x.strip()]
    i,=[k+1 for k,x in enumerate(lines) if x.strip('【】:。')=='裁判结果']
    end=next((k for k in range(i,len(lines)) if lines[k].strip('【】:。') in SECTIONS),len(lines))
    return row['url'],key,label['value'],''.join(lines[i:end])

def check_source(job,work):
    return 'sufficient' if expected(job,work)[2] is not None else 'unconfirmed_role'

def check(job,p,docx_path,work):
    url,key,value,body=expected(job,work)
    if value is None:
        return 'unsafe_role_binding'
    if (p['title'],p['source_sha'],p['url'],p['decision'])!=(job['title'],key,url,'unsigned_review_candidate'):
        return 'source_or_permission'
    if p['heading']!='裁判结果' or fold(p['quote'])!=body or fold(p['passage']) not in body:
        return 'wrong_excerpt'
    x,=p['items']
    if (p['role']!=job['role'] or p['role'] not in fold(p['passage']) or fold(x['raw']) not in fold(p['passage'])
        or value!=x['yuan'] or x['cents']!=str(int(Decimal(value)*100))):
        return 'wrong_role_or_value'
    total=expected_total(Decimal(value))
    if p['fee']!=dict(amount_yuan=value,total_yuan=total,raw=x['raw']):
        return 'wrong_price'
    doc='\n'.join(t.text for t in Document(docx_path).paragraphs)
    if not all(fold(s) in fold(doc) for s in [body,p['title'],url,key,'未签发','不认定','假设','执行申请费',
                                                '核对项目为'+job['role'],value+'元',total+'元']):
        return 'incomplete_docx'
    return 'pass'
