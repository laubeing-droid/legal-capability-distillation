"""Independent factual key for a frozen case, never imported by the solver.

Only the two official source snapshots are consulted. Neither the archive's
prior verdicts nor a model's predictions are inputs to this check.
"""
from datetime import date
from hashlib import sha256
from html.parser import HTMLParser
from pathlib import Path
import re
import subprocess

CASE_URL = "https://www.court.gov.cn/shenpan/xiangqing/459211.html"
CASE_SHA = "5e88f08e561cf6bacb871f82fc3476735ef4b89a351b5d613b9095d40bf33d79"
CODE_SHA = "ca57d778725a918472cc5f1a5b9b7f86ab8ed829401ace44388a14ea58d05e56"
DAY = r"[0-9]{4}年[0-9]{1,2}月[0-9]{1,2}日"


def require(test, reason):
    if not test:
        raise ValueError(reason)


def snapshot(path, expected):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == expected, "source digest mismatch")
    return data


def single(pattern, text):
    matches = list(re.finditer(pattern, text))
    require(len(matches) == 1, "missing or ambiguous evidence")
    return matches[0]


def parse_day(text):
    return date(*map(int, re.findall("[0-9]+", text)))


class Paragraphs(HTMLParser):
    def __init__(self):
        super().__init__()
        self.parts = None
        self.rows = []

    def handle_starttag(self, tag, attrs):
        if tag == "p":
            self.parts = []

    def handle_data(self, data):
        if self.parts is not None:
            self.parts.append(data)

    def handle_endtag(self, tag):
        if tag == "p" and self.parts is not None:
            self.rows.append("".join("".join(self.parts).split()))
            self.parts = None


def sections(raw):
    parser = Paragraphs()
    parser.feed(raw.decode("utf-8"))
    parser.close()
    rows = parser.rows
    tags = ["指导性案例249号", "裁判要点", "基本案情", "裁判结果", "裁判理由", "相关法条"]
    require(all(rows.count(k) == 1 for k in tags), "section identity")
    order = [rows.index(k) for k in tags]
    require(order == sorted(order) and order[-1]+1 < len(rows), "section order")
    parts = ["".join(rows[i+1:j]) for i, j in zip(order[1:], order[2:])]
    return (*parts, rows[order[-1]+1])


def number(text):
    # Restricted to the nonzero hundreds, tens and units present here.
    digits = "零一二三四五六七八九"
    m = re.fullmatch(r"(?:([一二三四五六七八九])百)?([一二三四五六七八九])十([一二三四五六七八九]?)", text)
    require(m, "unexpected numeral")
    a, b, c = (digits.index(x) if x else 0 for x in m.groups())
    return 100*a + 10*b + c


def statute(pdf, cite, key, reasoning):
    result = subprocess.run(["pdftotext", "-enc", "UTF-8", "-f", "16", "-l", "16",
                             "-layout", "-", "-"], input=pdf, capture_output=True,
                            check=True, timeout=30)
    text = "".join(result.stdout.decode("utf-8").split())
    source = re.fullmatch(r"《中华人民共和国民法典》第([0-9]+)条", cite)
    require(source, "unexpected law reference")
    article = int(source[1])
    name, p1, p2 = single(r"民法典第([一二三四五六七八九十百]+)条规定：“([^”]+)”“([^”]+)”",
                          reasoning).groups()
    require(number(name) == article == 188 and "第" + name + "条" in key, "article identity")
    body = single("第" + name + r"条【[^】]+】(.+?)第一百八十九条", text)[1]
    require(p1+p2 == body, "court quotations differ from statute")
    require("期间为三年" in p1 and "可以根据" in p2 and "决定延长" in p2,
            "ordinary rule or qualification omitted")
    elapsed_label = single(r"超过([一二三四五六七八九十百]+)年", body)[1]
    require("超过" + elapsed_label + "年" in key, "period not corroborated")
    return article, number(elapsed_label)


def timeline(facts, reasoning):
    due = single("(" + DAY + r")，借款合同约定的履行期限届满", facts)[1]
    ack = single("于(" + DAY + r")向[^。]*?加盖公章并签署“情况属实”", facts)[1]
    suit = single("(" + DAY + r")，原告[^。]*?提起本案诉讼", facts)[1]
    linked = single("案涉借款于(" + DAY + ")履行期限届满后，[^。]*?已于(" + DAY +
                    r")通过[^。]*?重新确认", reasoning)
    require((due, ack) == linked.groups(), "inconsistent maturity or acknowledgment")
    require("签收" in facts and "公告催收" in facts and "提出诉讼时效抗辩" in facts,
            "missing further demands or objection")
    return tuple(parse_day(v) for v in (due, ack, suit))


def disposition(text):
    # Reconstruct the two judgments, then require an exhaustive two-clause
    # cancellation and remand order tied to those same courts and dockets.
    lower = list(re.finditer(r"([^。；，：]+?人民法院)于(" + DAY +
                             r")作出(（[0-9]{4}）[^号]+号)民事判决：([^。]+)。", text))
    require(len(lower) == 2, "unexpected lower courts")
    courts = {}
    for level, tag, row in zip((1, 2), ("民初", "民终"), lower):
        court, day, docket, order = row.groups()
        require(tag in docket and "驳回" in order, "unexpected lower disposition")
        if level == 2:
            require("维持原判" in order, "missing affirmance")
        courts[court + docket + "民事判决"] = level
    day, docket, operative = single("最高人民法院提审本案并于(" + DAY +
        r")作出(（[0-9]{4}）最高法民再[0-9]+号)民事裁定：(.+)\Z", text).groups()
    parts = re.fullmatch(r"一、撤销(.+?)及(.+?)；二、本案发回(.+?人民法院)重审。", operative)
    require(parts and set(parts.groups()[:2]) == set(courts), "unverified order")
    require(parts[3] == lower[0][1], "wrong remand destination")
    require(parse_day(lower[0][2]) < parse_day(lower[1][2]) < parse_day(day), "order of decisions")
    # Both clauses fully matched. The monetary prayer in the facts is not an award.
    return parse_day(day), docket, sorted(courts[x] for x in parts.groups()[:2]), True, False


def truth(root: Path) -> dict:
    data = Path(root) / "data"
    name = sha256(CASE_URL.encode()).hexdigest()[:16] + ".html"
    key, facts, result, reasons, cite = sections(snapshot(data / "cases" / name, CASE_SHA))
    article, years = statute(snapshot(data / "official" / "code.pdf", CODE_SHA), cite, key, reasons)
    maturity, confirmed, filed = timeline(facts, reasons)
    review, review_no, vacated, remand, money = disposition(result)
    require(maturity < confirmed < filed < review, "chronology")
    anniversary = maturity.replace(year=maturity.year + years)
    after = filed > anniversary
    require(after and "已超过二十年" in reasons, "calendar comparison")
    # Read the court's findings. No dates-only inference about interruption,
    # expiry, enforceability or the start of a general statutory limitation.
    interrupted = "多次主张权利" in reasons and "有效中断" in reasons
    unexpired = all("多次中断而期间未届满" in x for x in (key, reasons))
    rejected = ("提出诉讼时效抗辩" in key and key.endswith("人民法院不予支持。")
                and "但不适用" in reasons and "最长权利保护期间" in reasons)
    require(interrupted and unexpired and rejected, "missing judicial findings")
    return dict(maturity=maturity.isoformat(), confirmed=confirmed.isoformat(),
                filed=filed.isoformat(), review_date=review.isoformat(), review_no=review_no,
                elapsed=(filed-maturity).days, article=article, years=years, after=after,
                ordinary_interrupted=interrupted, ordinary_unexpired=unexpired,
                defence_sustained=not rejected, vacated=vacated, remand=remand,
                money_awarded=money)
