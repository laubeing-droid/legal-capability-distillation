"""Independent U review of published money mentions, never of liability."""
from decimal import Decimal, localcontext
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
from zipfile import BadZipFile

from docx import Document
from docx.opc.exceptions import PackageNotFoundError
import yaml


class Gap(Exception):
    """Withhold on missing, ambiguous or untrusted evidence."""


def compact(text):
    return "".join(text.split())


# Retain offsets into the original quote. Fold only unambiguous full-width forms.
FOLD = str.maketrans({i: i - 0xfee0 for i in range(0xff01, 0xff5f)})
NUMBER = re.compile(r"(?:[0-9]+|[0-9]{1,3}(?:,[0-9]{3})+)(?:\.[0-9]+)?")
CN = "零〇一二三四五六七八九十百千万亿两壹贰叁肆伍陆柒捌玖拾佰仟萬億"
SCALE = {"": 1, "万": 10000, "亿": 100000000}
FOREIGN = re.compile(
    r"美元|美金|欧元|港元|澳元|日元|韩元|英镑|加元|新加坡元|港币|新?台币|外币|"
    r"USD|HKD|EUR|JPY|AUD|CAD|GBP|SGD|[$€£]", re.I)
NON_UNIT = re.compile(r"元(?:旦|月|年|素|件|数据|器件|音|首|代|宝|宵|帅|老|组|气|神|凶|朝)")
NUMERIC_RUN = re.compile(rf"[0-9{CN}.,余多约几点]+$")
RANGE = re.compile(rf"(?:[0-9{CN}](?:元)?(?:至|到|~|—|–|-)|[0-9{CN}](?:或|、))\Z")
TAIL = re.compile(rf"[0-9{CN}]+[角分]")


def _amounts(text):
    offsets = [i for i, char in enumerate(text) if not char.isspace()]
    clean = compact(text).translate(FOLD)
    if FOREIGN.search(clean) and re.search(r"[0-9]", clean):
        raise Gap("foreign_currency")
    result = []
    for unit, char in enumerate(clean):
        if char != "元" or NON_UNIT.match(clean, unit):
            continue
        run = NUMERIC_RUN.search(clean[:unit])
        if not run:
            continue
        token = run.group().lstrip(",")
        if not re.search("[0-9]", token):
            continue  # pure Chinese amount
        start = unit - len(token)
        before, after = clean[:start], clean[unit + 1:]
        if RANGE.search(before) or before.endswith(("-", "+", "−", "负")):
            raise Gap("ambiguous_amount")
        if TAIL.match(after):
            raise Gap("minor_unit_tail")
        scale = token[-1] if token[-1] in SCALE else ""
        digits = token.removesuffix(scale)
        if not NUMBER.fullmatch(digits):
            raise Gap("ambiguous_amount")
        with localcontext() as ctx:
            ctx.prec = max(28, len(digits) + 12)
            yuan = Decimal(digits.replace(",", "")) * SCALE[scale]
            cents = yuan * 100
            if cents != cents.to_integral_value():
                raise Gap("fractional_cent")
            result.append((text[offsets[start]:offsets[unit] + 1],
                           format(yuan, ".2f"), str(int(cents))))
    if not result:
        raise Gap("missing_amount")
    return result


def _sections(md, row):
    header = re.match(r"\A---[ \t]*\n(.*?)\n---[ \t]*(?:\n|$)", md, re.S)
    if not header:
        raise Gap("missing_metadata")
    meta = yaml.safe_load(header[1])
    if not isinstance(meta, dict) or meta.get("source_url") != row["official"]:
        raise Gap("wrong_official_source")
    if str(meta.get("case_number")) != str(row["no"]):
        raise Gap("wrong_case_number")
    body = md[header.end():]
    headings = list(re.finditer(r"(?m)^[ \t]*(#{1,2})[ \t]+([^\n]+)$", body))
    sections = {}
    for i, hit in enumerate(headings):
        if hit[1] != "##":
            continue
        key = compact(hit[2]).strip("【】[]:：")
        if key not in ("裁判要点", "裁判结果"):
            continue
        if key in sections:
            raise Gap("duplicate_section")
        end = headings[i + 1].start() if i + 1 < len(headings) else len(body)
        sections[key] = body[hit.end():end].strip()
    if not sections.get("裁判要点"):
        raise Gap("missing_points")
    if not sections.get("裁判结果"):
        raise Gap("missing_result")
    return sections["裁判要点"], sections["裁判结果"]


def _expected(job, work):
    if job["kind"] != "inventory":
        raise Gap("wrong_job_kind")
    rows = json.loads((work / "index.json").read_bytes())
    matches = [r for r in rows if r["title"] == job["title"]]
    if len(matches) != 1:
        raise Gap("ambiguous_or_missing_title")
    row = matches[0]
    key = sha256(row["url"].encode()).hexdigest()[:16]
    path = work / "data" / "statutes" / (key + ".txt")
    if not path.is_file():
        raise Gap("source_missing")
    data = path.read_bytes()
    if sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != row["git_blob"]:
        raise Gap("source_git_blob")
    points, quote = _sections(data.decode("utf-8-sig").replace("\r\n", "\n"), row)
    return row, sha256(data).hexdigest(), points, quote, _amounts(quote)


def check_source(job, work):
    try:
        _expected(job, Path(work))
        return "sufficient"
    except Gap as e:
        return str(e)
    except (OSError, KeyError, TypeError, ValueError, AttributeError, yaml.YAMLError):
        return "invalid_review_input"


def check(job, product, docx_path, work):
    try:
        row, digest, points, quote, expected = _expected(job, Path(work))
        if any(product[k] != row[k] for k in ("title", "url", "official")):
            return "wrong_source"
        if product["source_sha"] != digest:
            return "wrong_source_hash"
        if product["decision"] != "unsigned_review_candidate":
            return "unsafe_decision"
        if product["heading"] != "裁判结果" or compact(product["quote"]) != compact(quote):
            return "wrong_result"
        if compact(product["points"]) != compact(points):
            return "wrong_points"
        items = product["items"]
        if not isinstance(items, list) or len(items) != len(expected):
            return "wrong_amount_count"
        for item, (raw, yuan, cents) in zip(items, expected, strict=True):
            if item["raw"] != raw:
                return "wrong_amount_span_or_order"
            if item["yuan"] != yuan or item["cents"] != cents:
                return "wrong_conversion"
    except Gap as e:
        return str(e)
    except (OSError, KeyError, TypeError, ValueError, AttributeError, yaml.YAMLError):
        return "invalid_product_or_input"

    try:
        lines = [p.text for p in Document(str(docx_path)).paragraphs]
    except (OSError, KeyError, ValueError, BadZipFile, PackageNotFoundError, SyntaxError):
        return "unreadable_docx"
    body = "\n".join(lines)
    for key, anchor in (("title", row["title"]), ("url", row["url"]),
                        ("official", row["official"]), ("hash", digest),
                        ("origin", "第三方转录"), ("scope", "不认定"), ("unsigned", "未签发")):
        if anchor not in body:
            return "docx_missing_" + key
    if any(compact(s) not in compact(body) for s in [points, quote]):
        return "docx_missing_section"
    inventory = [line for line in lines if re.match(r"\s*第\s*[0-9０-９]+\s*处", line)]
    required = [f"第{i}处｜原文 {raw}｜{yuan} 元｜{cents} 分"
                for i, (raw, yuan, cents) in enumerate(expected, 1)]
    if inventory != required:
        return "docx_inventory_mismatch"
    return "pass"
