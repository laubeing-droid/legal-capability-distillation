"""Independent, read-only case and DOCX audit. No execution-side imports."""
from datetime import date
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import unicodedata

from docx import Document
import fitz
from lxml import html

PDF_SHA = "ca57d778725a918472cc5f1a5b9b7f86ab8ed829401ace44388a14ea58d05e56"
SECTIONS = {
    "关键词", "裁判要点", "相关法条", "基本案情", "裁判结果", "裁判理由",
    "调解结果", "调解指引", "调解经过", "执行要点", "执行结果", "执行理由",
    "执行经过", "裁判摘要", "基本事实", "裁判主文",
}
DOCKET = re.compile(r"\((?:19|20)[0-9]{2}\)[一-龥a-z0-9()]{1,32}[0-9]号")
NUMBER = r"[零〇一二三四五六七八九十百千两0-9]+"
CITE = re.compile(rf"《中华人民共和国民法典》第({NUMBER})条(?!之{NUMBER})(第?{NUMBER}[款项])?")
DATE = re.compile(r"(?<![0-9])((?:19|20)[0-9]{2})年([0-9]{1,2})月([0-9]{1,2})日")


class Rejected(Exception):
    pass


def require(condition, code):
    if not condition:
        raise Rejected(code)


def fold(text):
    return "".join(unicodedata.normalize("NFKC", text).split())


def canon(text):
    return fold(text).lower().translate(str.maketrans("〔〕[]", "()()"))


def docket_type(token):
    return (DOCKET.fullmatch(token) and re.search("[民刑商行执赔知申再终初审监破裁撤抗]", token)
            and not re.search("鉴定|鉴字|证字|处告字|处罚字", token))


def in_context(token, body):
    return re.search(re.escape(token) + r".{0,26}(?:判决|调解|裁定|通知|决定|案件|立案|民事|刑事|行政|执行)", body)


def interval(quote):
    seen = []
    for parts in DATE.findall(quote):
        try:
            day = date(*map(int, parts))
        except ValueError:
            continue
        if day not in seen:
            seen.append(day)
        if len(seen) == 2:
            start, end = sorted(seen)
            return start.isoformat(), end.isoformat(), (end - start).days
    raise Rejected("insufficient_dates")


@lru_cache(maxsize=1)
def pdf_index(data):
    """Derive Chinese aliases from the actual visible headings, indexed in page order."""
    require(sha256(data).hexdigest() == PDF_SHA, "pdf_hash")
    rows, aliases = {}, {}
    with fitz.open(stream=data, filetype="pdf") as doc:
        for page_no, page in enumerate(doc, start=1):
            for line in page.get_text().splitlines():
                heading = re.match(r"^第([零一二三四五六七八九十百千]+)条\s", line.strip())
                if heading:
                    row = len(rows) + 1
                    rows[row] = (page_no, line.strip())
                    aliases[heading[1]] = row
    require(len(rows) == len(aliases) == 1260, "pdf_structure")
    return rows, aliases


def locate(body, work):
    hit = CITE.search(body)
    require(hit, "missing_civil_code_citation")
    rows, aliases = pdf_index((work / "data/official/code.pdf").read_bytes())
    key = hit[1].replace("〇", "零").replace("两", "二")
    index = int(key) if key.isdecimal() else aliases.get(key)
    require(index in rows, "unresolved_civil_code_citation")
    return hit, index, *rows[index]


def source(job, work):
    """The only authority for an excerpt is the source page, never the proposed quote."""
    heading = {"cite": "裁判要点", "date": "基本案情"}[job["kind"]]
    matches = [r for r in json.loads((work / "index.json").read_bytes())
               if r["title"] == job["title"]]
    require(len(matches) == 1, "ambiguous_source")
    row = matches[0]
    name = sha256(row["url"].encode()).hexdigest()[:16] + ".html"
    path = work / "data/cases" / name
    require(path.is_file(), "missing_source")
    raw = path.read_bytes()
    doc = html.fromstring(raw.decode("utf-8"))
    nodes = doc.xpath('//div[contains(concat(" ",normalize-space(@class)," ")," txt_txt ")]')
    require(len(nodes) == 1, "page_structure")
    body = fold(nodes[0].text_content())
    require(re.search(r"指导性?案例第?" + str(int(row["no"])) + "号", fold(doc.text_content())), "case_id")

    # Standalone labels can be inside a paragraph, an inline emphasis tag or BR text.
    blocks = [fold(t) for t in nodes[0].itertext() if t.strip()]
    labels = {i: s.strip("【】:[]。") for i, s in enumerate(blocks) if s.strip("【】:[]。") in SECTIONS}
    starts = [i for i, label in labels.items() if label == heading]
    require(len(starts) == 1, "missing_or_ambiguous_heading")
    start = starts[0]
    end = next((i for i in labels if i > start), len(blocks))
    quote = "".join(blocks[start + 1:end])
    require(quote and quote in body, "missing_excerpt")
    normalized = canon(body)
    require(any(docket_type(t) and in_context(t, normalized) for t in DOCKET.findall(normalized)),
            "no_contextual_docket")
    detail = interval(quote) if job["kind"] == "date" else locate(body, work)
    return row["url"], sha256(raw).hexdigest(), heading, quote, normalized, detail


def check_source(job, work):
    """Assess whether the source meets the mechanical evidence contract, irrespective of a run."""
    try:
        source(job, Path(work))
    except Rejected as e:
        return str(e)
    except (KeyError, TypeError, ValueError, OSError) as e:
        return "source_error_" + type(e).__name__
    return "sufficient"


def check(job, product, docx_path, work):
    """Return 'pass' only after checking the product against both source and DOCX."""
    try:
        url, digest, heading, quote, body, detail = source(job, Path(work))
        p = product
        require(p["decision"] == "unsigned_review_candidate", "unauthorized")
        require((p["title"], p["url"], p["source_sha"]) == (job["title"], url, digest), "identity")
        require(p["heading"] == heading and fold(p["quote"]) == quote, "wrong_excerpt")
        require(isinstance(p["dockets"], list) and p["dockets"], "dockets")
        tokens = [canon(t) for t in p["dockets"]]
        require(all(docket_type(t) and t in body for t in tokens), "docket_type_or_source")
        require(any(in_context(t, body) for t in tokens), "no_docket_context")
        try:
            doc_text = "\n".join(para.text for para in Document(docx_path).paragraphs)
            text = fold(doc_text)
        except Exception:
            return "unreadable_docx"
        require(all(fold(t) in text for t in [job["title"], url, digest, quote, "未签发"]), "docx_source")
        require(all(t in canon(text) for t in tokens), "docx_dockets")
        if job["kind"] == "date":
            start, end, days = detail
            dates = p["dates"]
            require(type(dates["days"]) is int and
                    (dates["start_date"], dates["end_date"], dates["days"]) == detail, "date_mismatch")
            require(all(t in text for t in [start, end, "不认定"]) and
                    re.search(rf"(?<![0-9]){days}\s*天", unicodedata.normalize("NFKC", doc_text)), "docx_date")
        else:
            hit, index, page, first_line = detail
            c = p["citation"]
            raw = fold(c["raw"])
            require(raw in {hit[0], hit[0].removesuffix(hit[2] or "")}, "wrong_citation")
            require(type(c["index"]) is int and type(c["page"]) is int and
                    (c["index"], c["page"], c["pdf_sha"]) == (index, page, PDF_SHA)
                    and fold(c["text"]) == fold(first_line), "wrong_pdf_location")
            require(all(t in text for t in [raw, fold(first_line), f"第{page}页"]), "docx_citation")
    except Rejected as e:
        return str(e)
    except (KeyError, TypeError, ValueError, OSError) as e:
        return "invalid_" + type(e).__name__
    return "pass"
