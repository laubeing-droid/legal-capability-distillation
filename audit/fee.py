"""Audit a single hypothetical execution fee on archived case text.

This is a regression of arithmetic and evidence binding. Neither identification of
the enforceable amount nor determination of an actual fee is part of this task.
"""
from decimal import Decimal, ROUND_HALF_UP
from hashlib import sha256
import json
from pathlib import Path
import re

from docx import Document
from lxml import html

if __package__:
    from .check import SECTIONS, Rejected, fold, require
else:
    from check import SECTIONS, Rejected, fold, require


# Narrow lexical scope. Every 元 must be covered by a complete positive amount.
MONEY = re.compile(r"(?P<n>(?:[1-9][0-9]{0,2}(?:[,，][0-9]{3})+|0|[1-9][0-9]*)"
                   r"(?:\.[0-9]{1,2})?)(?P<scale>万?)元")
FOREIGN = re.compile(r"美元|美金|港[元币]|欧元|日[元圆]|英镑|外币|澳[元币]|新台币|台[币元]|"
                     r"韩[元币]|加元|新加坡元|法郎|卢布|[€$£]|USD|HKD|JPY|EUR|GBP", re.I)
UNITS = "零〇一二三四五六七八九十百千万亿两壹贰叁肆伍陆柒捌玖拾佰仟萬億"
PREFIX = re.compile(rf"(?:[{UNITS}0-9.负±+~～—–－−﹣\-至到约余近逾超]|以上|以下|不足|超过|不少于|不满|不低于|不高于|至少|至多|左右)$")
SUFFIX = re.compile(r"以上|以下|左右|上下|以内|起算|至[0-9]|到[0-9]|[余多~～—–－−﹣\-]|[0-9零一二三四五六七八九十]+[角分]")


def compact(s):
    return "".join(s.split())


def single_amount(quote):
    require(not FOREIGN.search(quote), "foreign_currency")
    require(not re.search(r"[0-9][，,]?[0-9]*[万亿]?(?:至|到|~|～|—|－|−|﹣|-|、|或)(?:人民币)?[0-9.，,]+万?元", quote),
            "range_or_alternatives")
    matches = list(MONEY.finditer(quote))
    require(matches, "missing_amount")
    require(len(matches) == quote.count("元") and not re.search(r"[0-9一二三四五六七八九十百千万亿壹贰叁拾佰仟]圆", quote),
            "unparsed_amount")
    amounts, tokens = set(), set()
    for m in matches:
        before = quote[:m.start()]
        after = quote[m.end():]
        prefix = re.sub(r'(?:人民币|￥|¥)+$', '', before)
        require(not re.search(r"[0-9][，,]$", prefix) and not PREFIX.search(prefix)
                and not SUFFIX.match(after), "uncertain_amount")
        require(len(m["n"]) <= 22, "unsupported_amount")
        amount = Decimal(re.sub("[,，]", "", m["n"])) * (10000 if m["scale"] else 1)
        require(amount > 0, "nonpositive_amount")
        amounts.add(amount)
        tokens.add(m[0])
        if before.endswith("人民币"):
            tokens.add("人民币" + m[0])
    require(len(amounts) == 1, "multiple_amounts")
    return amounts.pop(), tokens


def expected_total(amount):
    # B4 judge.py price(): independent continuous-band identity for checking only.
    if amount <= 10_000:
        total = Decimal(50)
    elif amount <= 500_000:
        total = Decimal("0.015") * amount - 100
    elif amount <= 5_000_000:
        total = Decimal("0.01") * amount + 2400
    elif amount <= 10_000_000:
        total = Decimal("0.005") * amount + 27400
    else:
        total = Decimal("0.001") * amount + 67400
    return str(total.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP))


def source(job, work):
    require(job["kind"] == "fee" and job["title"], "invalid_job")
    rows = [r for r in json.loads((work / "index.json").read_bytes()) if r["title"] == job["title"]]
    require(len(rows) == 1, "ambiguous_source")
    row = rows[0]
    name = sha256(row["url"].encode()).hexdigest()[:16] + ".html"
    path = work / "data/cases" / name
    require(path.is_file(), "missing_source")
    raw = path.read_bytes()
    dom = html.fromstring(raw.decode("utf-8"))
    require(re.search(r"指导性?案例第?" + str(int(row["no"])) + "号", fold(dom.text_content())), "case_id")
    body = dom.xpath('//div[contains(concat(" ",normalize-space(@class)," ")," txt_txt ")]')
    require(len(body) == 1, "page_structure")
    blocks = [compact(t) for t in body[0].itertext() if t.strip()]
    markers = {i: s for i, line in enumerate(blocks) if (s := fold(line).strip("【】:[]。")) in SECTIONS}
    starts = [i for i, s in markers.items() if s == "裁判结果"]
    require(len(starts) == 1, "missing_or_ambiguous_heading")
    start, = starts
    end = next((i for i in markers if i > start), len(blocks))
    quote = "".join(blocks[start + 1:end])
    require(quote and quote in compact(body[0].text_content()), "missing_excerpt")
    amount, tokens = single_amount(quote)
    return row["url"], sha256(raw).hexdigest(), quote, tokens, f"{amount:.2f}", expected_total(amount)


def check_source(job, work):
    try:
        source(job, Path(work))
    except Rejected as e:
        return str(e)
    except (KeyError, TypeError, ValueError, OSError, ArithmeticError) as e:
        return "source_error_" + type(e).__name__
    return "sufficient"


def check(job, product, docx_path, work):
    try:
        url, digest, quote, tokens, amount, total = source(job, Path(work))
        p = product
        require(p["decision"] == "unsigned_review_candidate", "unauthorized")
        require((p["title"], p["url"], p["source_sha"]) == (job["title"], url, digest), "identity")
        require(p.get("heading", "裁判结果") == "裁判结果" and compact(p["quote"]) == quote, "wrong_excerpt")
        fee = p["fee"]
        require(compact(fee["raw"]) in tokens and fee["amount_yuan"] == amount, "amount_mismatch")
        require(fee["total_yuan"] == total, "fee_mismatch")
        try:
            text = "\n".join(para.text for para in Document(docx_path).paragraphs)
        except Exception:
            return "unreadable_docx"
        flat = compact(text)
        require(all(compact(t) in flat for t in [job["title"], url, digest, quote]), "docx_source")
        require(all(t in flat for t in ["未签发", "不认定", "假设", "执行申请费"]), "docx_boundary")
        # Repeated amounts from the quoted decision alone do not establish a calculation.
        outside = flat.replace(quote, "")
        require(all(re.search(r"(?<![0-9.,])" + re.escape(v) + "元", outside)
                    for v in (amount, total)), "docx_fee")
    except Rejected as e:
        return str(e)
    except (KeyError, TypeError, ValueError, OSError, ArithmeticError) as e:
        return "invalid_" + type(e).__name__
    return "pass"
