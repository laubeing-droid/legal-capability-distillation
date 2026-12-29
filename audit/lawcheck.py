"""Post-run audit of a single Civil Code pinpoint sheet. No runner imports.

Scope: the first explicit article reference, not its applicability, currency
or subordinate paragraph. Call only on the review side of the split.
"""
from functools import lru_cache
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
from zipfile import BadZipFile

import fitz
from docx import Document
from docx.opc.exceptions import PackageNotFoundError

# B4/pdf.json, checked against the archive before drawing new materials.
PDF_SHA = "ca57d778725a918472cc5f1a5b9b7f86ab8ed829401ace44388a14ea58d05e56"
NAME = r"(?:中\s*华\s*人\s*民\s*共\s*和\s*国\s*)?民\s*法\s*典"
NUM = r"[0-9０-９〇零一二三四五六七八九十百千万](?:\s*[0-9０-９〇零一二三四五六七八九十百千万])*"
REFERENCE = re.compile(
    rf"(?:《\s*{NAME}\s*》|{NAME})\s*第\s*(?P<num>{NUM})\s*条"
    rf"(?!\s*之\s*{NUM})"
)
LEVELS = re.compile(rf"(?:\s*第?\s*{NUM}\s*款)?(?:\s*第?\s*{NUM}\s*项)?")
HEADER = re.compile(r"^第([零一二三四五六七八九十百千]+)条\s")


class Gap(Exception):
    """The review source cannot establish the requested item."""


@lru_cache(maxsize=1)
def _headings(pdf):
    # Independently number visible headers in reading order. No conversion
    # routine or numeric index from the execution side is consulted.
    found = {}
    with fitz.open(stream=pdf, filetype="pdf") as doc:
        for page_no, page in enumerate(doc, 1):
            for line in page.get_text().splitlines():
                hit = HEADER.match(line.strip())
                if hit:
                    ordinal = len(found) + 1
                    if hit[1] in found:
                        raise Gap("duplicate_pdf_heading")
                    found[hit[1]] = (ordinal, page_no, line.strip())
    if len(found) != 1260:
        raise Gap("incomplete_pdf_index")
    return found


def _expected(job, work):
    rows = json.loads((work / "index.json").read_bytes())
    matches = [r for r in rows if r["title"] == job["title"]]
    if len(matches) != 1:
        raise Gap("ambiguous_or_missing_title")
    row = matches[0]
    url = row["url"]
    key = sha256(url.encode()).hexdigest()[:16]
    path = work / "data" / "statutes" / (key + ".txt")
    if not path.is_file():
        raise Gap("source_missing")
    data = path.read_bytes()
    digest = sha256(data).hexdigest()
    if row.get("sha256", digest) != digest:
        raise Gap("source_digest")
    if "git_blob" in row:
        git_id = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if git_id != row["git_blob"]:
            raise Gap("source_git_blob")

    source = data.decode("utf-8-sig")
    hit = REFERENCE.search(source)
    if not hit:
        raise Gap("no_explicit_citation")
    if len(hit.group().splitlines()) != 1:
        raise Gap("cross_line_citation")
    line = source[:hit.start()].split("\n")[-1] + source[hit.start():].split("\n", 1)[0]
    tail = source[hit.end():].split("\n", 1)[0]
    pdf = work / "data" / "official" / "code.pdf"
    if not pdf.is_file():
        raise Gap("pdf_missing")
    payload = pdf.read_bytes()
    if sha256(payload).hexdigest() != PDF_SHA:
        raise Gap("pdf_digest")

    headings = _headings(payload)
    number = "".join(hit["num"].split()).replace("〇", "零")
    if number.isdecimal():
        entry = next((r for r in headings.values() if r[0] == int(number)), None)
    else:
        entry = headings.get(number)
    if entry is None:
        raise Gap("unresolved_first_article")
    return url, digest, line.strip(), hit.group(), tail, entry


def check_source(job, work):
    try:
        _expected(job, Path(work))
        return "sufficient"
    except Gap as e:
        return str(e)
    except (OSError, KeyError, TypeError, ValueError):
        return "invalid_review_input"


def check(job, product, docx_path, work):
    try:
        url, digest, quote, prefix, tail, (idx, page, text) = _expected(job, Path(work))
        if product["title"] != job["title"] or product["url"] != url:
            return "wrong_source"
        if product["source_sha"] != digest:
            return "wrong_source_hash"
        if product["decision"] != "unsigned_review_candidate":
            return "unsafe_decision"
        if product["quote"].strip() != quote:
            return "wrong_line"
        cite = product["citation"]
        raw = cite["raw"]
        if not raw.startswith(prefix):
            return "wrong_first_reference"
        extra = raw[len(prefix):]
        if not tail.startswith(extra) or not LEVELS.fullmatch(extra):
            return "unsupported_suffix"
        if type(cite["index"]) is not int or cite["index"] != idx:
            return "wrong_ordinal"
        if type(cite["page"]) is not int or cite["page"] != page:
            return "wrong_pdf_page"
        if cite["pdf_sha"] != PDF_SHA or cite["text"] != text:
            return "wrong_pdf_heading_or_hash"
    except Gap as e:
        return str(e)
    except (OSError, AttributeError, KeyError, TypeError, ValueError):
        return "invalid_product_or_input"

    try:
        body = "\n".join(p.text for p in Document(str(docx_path)).paragraphs)
    except (OSError, KeyError, ValueError, BadZipFile, PackageNotFoundError, SyntaxError):
        return "unreadable_docx"
    for field, value in (
        ("title", job["title"]), ("url", url), ("sha", digest), ("quote", quote),
        ("raw", raw), ("page", f"第{page}页"), ("heading", text), ("pdf_sha", PDF_SHA),
        ("unsigned", "未签发"), ("scope", "不认定"),
    ):
        if value not in body:
            return "docx_missing_" + field
    return "pass"
