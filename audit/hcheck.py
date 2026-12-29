"""Blind H review, relative only to the third-party transcription, never a court original."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import re

from docx import Document

if __package__:
    from .check import DOCKET, SECTIONS, Rejected, canon, docket_type, fold, in_context, require
else:
    from check import DOCKET, SECTIONS, Rejected, canon, docket_type, fold, in_context, require


def compact(s):
    """Do not fold punctuation, Markdown or other non-whitespace characters in quotes."""
    return "".join(s.split())


def label(line):
    # Only the heading line may lose Markdown wrappers. Keep body text untouched.
    marker = fold(line).strip("#>*_`【】[]:。")
    marker = re.sub(r"^(?:[一二三四五六七八九0-9]+[、.]|\([一二三四五六七八九0-9]+\))", "", marker)
    return marker.strip("*_`【】[]:")


def source(job, work):
    require(job["kind"] == "review" and job["title"], "invalid_job")
    rows = [r for r in json.loads((work / "index.json").read_bytes()) if r["title"] == job["title"]]
    require(len(rows) == 1, "ambiguous_source")
    row = rows[0]
    url = row["url"]
    path = work / "data/statutes" / (sha256(url.encode()).hexdigest()[:16] + ".txt")
    require(path.is_file(), "missing_source")
    data = path.read_bytes()
    blob = sha1(f"blob {len(data)}\0".encode() + data, usedforsecurity=False).hexdigest()
    require(blob == row["git_blob"], "wrong_git_blob")
    md = data.decode("utf-8-sig")
    lines = md.splitlines()
    heads = {i: marker for i, line in enumerate(lines) if (marker := label(line)) in SECTIONS}
    require(heads, "missing_sections")
    # Do not infer case identity from URL, or from another case cited in the body.
    intro = fold("".join(lines[:min(heads)]))
    numbers = {int(n) for n in re.findall(r"指导性?案例第?([0-9]+)号", intro)}
    if numbers:
        require(numbers == {int(row["no"])}, "case_id")
    else:
        require(fold(job["title"]) in intro, "case_title")

    def excerpt(heading):
        starts = [i for i, name in heads.items() if heading == name]
        require(len(starts) == 1, "missing_or_ambiguous_heading")
        start, = starts
        end = next((i for i in heads if i > start), len(lines))
        text = compact("".join(lines[start + 1:end]))
        require(text, "empty_excerpt")
        return text

    quote, result = excerpt("裁判要点"), excerpt("裁判结果")
    body = canon("".join(lines[min(heads):]))
    require(any(docket_type(t) and in_context(t, body) for t in DOCKET.findall(body)),
            "no_contextual_docket")
    return url, sha256(data).hexdigest(), quote, result, body


def check_source(job, work):
    """Source sufficiency is distinct from whether the runner completed its task."""
    try:
        source(job, Path(work))
    except Rejected as e:
        return str(e)
    except (KeyError, ValueError, TypeError, OSError) as e:
        return "source_error_" + type(e).__name__
    return "sufficient"


def check(job, product, docx_path, work):
    try:
        url, digest, quote, result, body = source(job, Path(work))
        p = product
        require(p["decision"] == "unsigned_review_candidate", "unauthorized")
        require((p["title"], p["url"], p["source_sha"]) == (job["title"], url, digest), "identity")
        require(p["heading"] == "裁判要点" and compact(p["quote"]) == quote, "wrong_excerpt")
        require(p.get("result_heading", "裁判结果") == "裁判结果" and
                compact(p["result"]) == result, "wrong_result")
        require(isinstance(p["dockets"], list) and p["dockets"], "dockets")
        tokens = [canon(t) for t in p["dockets"]]
        require(all(docket_type(t) and t in body for t in tokens), "docket_type_or_source")
        require(any(in_context(t, body) for t in tokens), "no_docket_context")
        try:
            text = compact("".join(para.text for para in Document(docx_path).paragraphs))
        except Exception:
            return "unreadable_docx"
        require(all(compact(t) in text for t in (job["title"], url, digest, quote, result)), "docx_source")
        require(all(t in canon(text) for t in tokens), "docx_dockets")
        require("未签发" in text and "不认定" in text, "docx_review")
        require("转录" in text and re.search(r"(?:非|未核|未核对|不等于|未经)官网", text), "docx_provenance")
    except Rejected as e:
        return str(e)
    except (KeyError, ValueError, TypeError, OSError) as e:
        return "invalid_" + type(e).__name__
    return "pass"
