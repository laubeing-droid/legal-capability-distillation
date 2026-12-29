"""P review: resolve one catalogue identity, then apply both frozen audits."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import re

from . import lawcheck, period


def resolve(job, work):
    """Resolve the shorthand independently of the runner's search results."""
    title = job.get("title")
    if job.get("kind") != "joint" or not isinstance(title, str) or not title.strip():
        raise ValueError("invalid_joint_job")
    prefix = "最高人民法院关于审理" + title + "案件"
    rows = json.loads((Path(work) / "index.json").read_bytes())
    found = [row for row in rows
             if row["title"].startswith(prefix) and row["title"][len(prefix):].strip()]
    if len(found) != 1:
        raise ValueError("ambiguous_or_missing_title")
    return found[0]


def _identity(job, work):
    row = resolve(job, work)
    key = sha256(row["url"].encode()).hexdigest()[:16]
    path = Path(work) / "data" / "statutes" / (key + ".txt")
    if not path.is_file():
        raise ValueError("source_missing")
    data = path.read_bytes()
    if sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != row.get("git_blob"):
        raise ValueError("source_git_blob")
    # Only a standalone title line counts. A reference in running text is insufficient.
    title = "".join(row["title"].split())
    lines = data.decode("utf-8-sig").splitlines()
    for line in lines:
        label = re.sub(r"^#{1,6}\s*", "", line.strip()).strip("*# ")
        if "".join(label.split()) in (title, "《" + title + "》"):
            return dict(title=row["title"], kind="period")
    raise ValueError("source_title_mismatch")


def _review(job, work, candidate):
    try:
        full = _identity(job, work)
    except (json.JSONDecodeError, UnicodeError, OSError, KeyError, TypeError, AttributeError):
        return "invalid_review_input"
    except ValueError as error:
        return str(error)
    pinpoint = dict(full, kind="law")
    if candidate is None:
        a = period.check_source(full, work)
        b = lawcheck.check_source(pinpoint, work)
        expected = "sufficient"
    else:
        product, docx_path = candidate
        if not isinstance(product, dict) or "cite_line" not in product:
            return "missing_cite_line"
        a = period.check(full, product, docx_path, work)
        b = lawcheck.check(pinpoint, dict(product, quote=product["cite_line"]), docx_path, work)
        expected = "pass"
    errors = [role + "_" + result for role, result in (("period", a), ("law", b))
              if result != expected]
    return "+".join(errors) or expected


def check_source(job, work):
    return _review(job, work, None)


def check(job, product, docx_path, work):
    return _review(job, work, (product, docx_path))
