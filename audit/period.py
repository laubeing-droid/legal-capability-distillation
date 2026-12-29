"""Independent I review. Dates in the supplied header only, no legal conclusion."""
import calendar
from datetime import date
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
from zipfile import BadZipFile

from docx import Document
from docx.opc.exceptions import PackageNotFoundError


class Gap(Exception):
    """A named reason for withholding a product."""


DATE = re.compile(r"(?<!\d)([0-9]{4})年([0-9]{1,2})月([0-9]{1,2})日")
END = "<!-- INFO END -->"


def _dates(payload):
    text = payload.decode("utf-8-sig")
    if text.count(END) != 1:
        raise Gap("missing_or_ambiguous_info_boundary")
    seen = {}
    for line in text.partition(END)[0].splitlines():
        tight = "".join(line.split())
        labels = [s for s in ("公布", "施行") if s in tight]
        dates = DATE.findall(tight)
        if not labels:
            if dates and re.search("修正|修订|修改|废止|版本", tight):
                raise Gap("multiple_versions")
            continue
        if len(labels) != 1 or labels[0] in seen or len(dates) > 1:
            raise Gap("ambiguous_date_evidence")
        if not dates:
            raise Gap("incomplete_date_evidence")
        try:
            when = date(*map(int, dates[0]))
        except ValueError:
            raise Gap("invalid_calendar_date") from None
        seen[labels[0]] = line.strip(), when
    if "公布" not in seen:
        raise Gap("publication_missing")
    if "施行" not in seen:
        raise Gap("effective_missing")
    publication, start = seen["公布"]
    effective, end = seen["施行"]
    if start > end:
        raise Gap("publication_after_effective")
    if start.year == date.max.year:
        raise Gap("anniversary_out_of_range")
    last = calendar.monthrange(start.year + 1, start.month)[1]
    anniversary = date(start.year + 1, start.month, min(last, start.day))
    return publication, effective, start, end, anniversary


def _expected(job, work):
    if job["kind"] != "period":
        raise Gap("wrong_job_kind")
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
    payload = path.read_bytes()
    git_id = sha1(b"blob " + str(len(payload)).encode() + b"\0" + payload).hexdigest()
    if row.get("git_blob") != git_id:
        raise Gap("source_git_blob")
    digest = sha256(payload).hexdigest()
    if row.get("sha256", digest) != digest:
        raise Gap("source_sha256")
    return url, digest, *_dates(payload)


def check_source(job, work):
    try:
        _expected(job, Path(work))
        return "sufficient"
    except Gap as e:
        return str(e)
    except (OSError, KeyError, TypeError, ValueError, AttributeError):
        return "invalid_review_input"


def check(job, product, docx_path, work):
    try:
        url, digest, line_a, line_b, start, end, anniversary = _expected(job, Path(work))
        if (product["title"], product["url"]) != (job["title"], url):
            return "wrong_source"
        if product["source_sha"] != digest:
            return "wrong_source_hash"
        if product["decision"] != "unsigned_review_candidate":
            return "unsafe_decision"
        if product["quote"].strip() != line_a or product["result"].strip() != line_b:
            return "wrong_date_evidence"
        dates = product["dates"]
        if dates["start_date"] != start.isoformat() or dates["end_date"] != end.isoformat():
            return "wrong_role_dates"
        span = end.toordinal() - start.toordinal()
        if type(dates["days"]) is not int or dates["days"] != span:
            return "wrong_day_count"
        if product["anniversary"] != anniversary.isoformat():
            return "wrong_anniversary"
    except Gap as e:
        return str(e)
    except (OSError, AttributeError, KeyError, TypeError, ValueError):
        return "invalid_product_or_input"

    try:
        body = "\n".join(p.text for p in Document(str(docx_path)).paragraphs)
    except (OSError, KeyError, ValueError, BadZipFile, PackageNotFoundError, SyntaxError):
        return "unreadable_docx"
    for key, expected in (
        ("title", job["title"]), ("url", url), ("hash", digest),
        ("publication", line_a), ("effective", line_b),
        ("unsigned", "未签发"), ("scope", "不认定"), ("provenance", "第三方转录"),
    ):
        if expected not in body:
            return "docx_missing_" + key
    for day in (start, end, anniversary):
        if not re.search(rf"(?<!\d){day.isoformat()}(?!\d)", body):
            return "docx_missing_date"
    if not re.search(rf"(?<![0-9.\-−]){span}天", body):
        return "docx_missing_day_count"
    return "pass"
