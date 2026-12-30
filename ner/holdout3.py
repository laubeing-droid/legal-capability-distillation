"""Third sealed Chinese S1 holdout. Standard library, no training or prediction data."""
import argparse
import hashlib
import json
import os
import re
import runpy
import sys
import unicodedata
from collections import Counter
from itertools import combinations
from pathlib import Path

DEST = Path("/workspace/ner-lab/holdout3")
SEALED = {
    "inputs.jsonl": "91b582d8f1bfd5fd4a9d9e176083f886a62976bef78e00b1371575b8a4b9556a",
    "holdout.jsonl": "94b5096deb7bebfeb861ad342d15e59a17a3e1877d29c720387110c483230fc3",
    "summary.json": "5bfa4901b3a08312ec44bfad2b8ac2faf963ce291ed30c7a121fc278ef414526",
}
PRIOR = {
    "holdout.py": "9598c67eb6832b616028a7307271d6146f6be400b978b2d2b50a7146663e92b9",
    "holdout2.py": "9fbea78de83ba0e01c1a1a590617611715cfabd6354c681d0940b9f2627a1fcb",
}
LABELS = {"人": "PER", "机": "ORG", "址": "address"}
MENTION = re.compile(r"〔([人机址])·([^〔〕]+)〕")

# Individually authored fictional matters. Delimiters are annotations only.
CASES = (
    ("package-tour", "出发前一晚，〔机·芳岭国际旅行社有限公司〕通知全团取消山地行程，改去购物街。〔人·姜晓梅〕当即提出退团，次日没有在集合点上车。旅行社能否扣除全部团费？"),
    ("parenting", "双方同意孩子平时随父亲〔人·赵启文〕生活。寒假第一周由母亲〔人·魏丹〕照料，〔人·魏丹〕于放假当天到校接孩子，假期结束前送回。"),
    ("canine", "询问笔录节选\n问：狗扑过来时，有人牵着吗？\n答：没有。后来〔人·谢翔〕从〔址·沐岩市杉林巷十五号〕跑出来，把狗唤回了院子。"),
    ("brand-opposition", "异议人〔机·润竹日化用品有限公司〕提交的三张包装设计图，只能说明图样曾经绘制。印刷厂出具的说明没有载明交货日期，尚难证明涉案商标在申请日前已经使用。"),
    ("false-mileage", "购车后第二次保养时，〔人·邱朝阳〕才从维修记录中发现，车辆两年前的里程就已超过交车时的表显数值。请向〔机·青禾旧机动车交易市场有限公司〕调取进场查验表。"),
    ("finding-fee", "我在小区群里说过，谁找回相机就给两千元。后来捡到相机的人直接送去了派出所，他说事先没看过那条消息。现在他来要这笔钱，我该怎么办？"),
    ("harassment", "申请人请求禁止〔人·方浩〕以尾随、堵门等方式干扰其生活。为避免暴露临时住处，申请人另将联系方式交给承办人员，未写入申请书副本。"),
    ("heating", "采暖费争议涉及〔址·平榕市文泉路三十六号四号楼二单元五〇二室〕。〔机·平榕市惠安供热有限公司〕称阀门从未关闭，住户则出示了上个采暖季的报停凭证。"),
    ("public-fares", "信息公开申请\n请〔机·石苑市交通运输局〕提供本次公交票价调整听证会的参加人遴选办法及听证笔录。笔录内涉及个人联系方式的部分，可先行遮去。"),
    ("bail", "解除取保候审决定书已于上周交给〔人·何嘉平〕。〔人·何嘉平〕在银行办理退还保证金手续时才发现，缴款凭证上登记的账户已经销户。"),
    ("festival-gifts", "订婚宴上交付的首饰有戒指、项链各一件。调解时〔人·许茜〕同意返还戒指，〔人·管建国〕则确认项链系生日时另外赠送，不再主张返还。"),
    ("franchise", "签约时，招商人员称已有十二家直营店。经走访，〔址·峦州市梅园北路十号〕挂牌经营的商户却是加盟商。建议要求〔机·九棠餐饮管理有限公司〕逐店说明出资关系。"),
    ("school-liability", "课间，学生〔人·杨乐〕在走廊转角滑倒。〔机·仙柳区实验小学〕提交的值班表上有两名教师，现有录像却只拍到事发后赶来的班主任。"),
    ("toll-fine", "暂扣车辆和作出处罚是两个行为。当事人起诉时只请求撤销处罚决定，庭审中才提出赔偿车辆停运造成的损失。请就新增请求另行征询意见。"),
    ("business-license", "市场监管人员在〔址·松翎县东环路七十二号临街一层〕发现无照经营的修鞋摊。店主〔人·曾志强〕主张摊位已交他人使用，执法记录中未见对实际经营人的询问。"),
    ("appointment", "兹聘请〔机·云梧律师事务所〕律师〔人·谭静〕担任本届职工代表大会的法律顾问。聘期自大会第一次会议召开之日起，至本届任期届满之日止。"),
    ("shop-fall", "事故发生在商场自动扶梯出口。〔人·郑明珠〕称自己被散落的包装带绊倒，保洁员说事后只在扶手旁捡到一张价签。双方同意下次开庭时播放连续录像。"),
    ("civil-absence", "寻人公告刊登后，申请宣告失踪的〔人·郭松林〕收到弟弟〔人·郭松涛〕从外地寄来的明信片。承办人记录了邮戳日期，嘱其将原件妥善保存。"),
    ("notarial-copy", "申办事项为证明毕业证书复印件与原件相符。〔机·燕渡市长青公证处〕通知〔人·姚敏〕在取证时一并领回原件，代领的还须出示授权委托书。"),
    ("return-tax", "这批货物先销售后退回，买方已经申报抵扣进项税额。双方正协商开具红字发票，合同中约定的含税单价维持不变。"),
    ("building-vote", "加装电梯的表决结果昨天贴在〔址·锦屏湾市福民里五幢一单元〕门口。一楼业主〔人·贺兰英〕要求查看原始票，理由是统计表把空置房算作了赞成票。"),
    ("record-correction", "户籍登记更正申请人：〔人·孙正安〕。\n拟更正事项：本人出生年份误录。所附出生登记存根由〔机·芦湾县妇幼保健院〕提供，请核验存根上的编号。"),
    ("rail-baggage", "旅客〔人·钱慧〕领取托运行李时发现箱锁被撬，拒绝在完好交付栏签名。承运人要求〔人·钱慧〕列明丢失物品及购置时间，以便核定赔偿。"),
    ("public-parking", "我方代理的〔机·岭杉停车管理有限公司〕同意开放夜间车位。共享范围仅限〔址·鹿平市兴业大道五号院北区〕，不包括院内已单独出售的车库。"),
    ("noncompete", "竞业限制期间，〔人·吴星宇〕在新单位负责食堂采购。原单位〔机·春麓光电科技有限公司〕未说明该岗位与离职前接触的芯片设计资料有何关联。"),
    ("street-noise", "来访人反映，每晚十点后仍能听见楼下排风机的轰鸣声。现场调解定于周五进行。\n会合地点：〔址·凌湖市安国街九号\n二层物业接待室〕。"),
    ("collection-calls", "债务人未按期还款，贷款人能否向紧急联系人说明欠款数额？委托书只写明在本人失联时可以代为转告回电，并未授权查询借款情况。"),
    ("promissory-note", "电子商业承兑汇票到期后，持票人〔机·桃石机电设备有限公司〕在系统中提示付款。承兑人〔机·陆桥重工集团有限公司〕次日回复拒付，理由为基础交易存在质量争议。"),
    ("membership", "会员除名决议未载明理由。〔人·周帆〕提出申诉后，〔机·安溪岭市摄影家协会〕回函称常务理事会将重新审议，并允许〔人·周帆〕到会陈述。"),
    ("repair-recall", "召回公告所列批次包括本户正在使用的燃气灶。上门登记表记载的用户为〔人·黄丽萍〕，安装地点为〔址·南塘川市石榴街四十八号七栋三〇一室〕，维修一栏仍为空白。"),
)

def check(condition):
    if not condition:
        raise ValueError("invalid holdout")


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def encode(record):
    return json.dumps(record, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf8") + b"\n"


def compile_one(marked):
    pieces = MENTION.split(marked)
    text = pieces[0]
    entities = []
    for i in range(1, len(pieces), 3):
        tag, value, suffix = pieces[i:i+3]
        check(value == value.strip() and len(value) > 1)
        a = len(text)
        text += value
        entities.append(dict(start=a, end=len(text), label=LABELS[tag]))
        text += suffix
    check(text and not set("〔〕\r\x00").intersection(text))
    return text, entities


def verify_bio(text, entities):
    tags = ["O"] * len(text)
    for entity in entities:
        a, b, t = entity["start"], entity["end"], entity["label"]
        check(t in LABELS.values() and 0 <= a < b <= len(text))
        check(all(tag == "O" for tag in tags[a:b]))
        tags[a] = "B-" + t
        tags[a+1:b] = ["I-" + t] * (b - a - 1)
    spans = []
    for i, tag in enumerate(tags):
        if tag.startswith("B-"):
            spans.append(dict(start=i, end=i+1, label=tag[2:]))
        elif tag.startswith("I-"):
            check(spans and spans[-1]["end"] == i and spans[-1]["label"] == tag[2:])
            spans[-1]["end"] += 1
    check(spans == entities)


def generate():
    rows = []
    for i, (case, marked) in enumerate(CASES, 1):
        text, entities = compile_one(marked)
        verify_bio(text, entities)
        rows.append(dict(id=f"s1c-{i:03d}", group=f"new/{case}", text=text, entities=entities))
    check(len(rows) == 30)
    for key in ("group", "id", "text"):
        check(len({r[key] for r in rows}) == len(rows))
    return rows


def normalize(s):
    return re.sub(r"\s+", "", unicodedata.normalize("NFKC", s).casefold())


def features(row):
    text, mentions = row["text"], set()
    masked = text
    for e in reversed(row["entities"]):
        a, b = e["start"], e["end"]
        mentions.add(normalize(text[a:b]))
        masked = masked[:a] + "#" + masked[b:]
    return normalize(text), normalize(masked), mentions


def overlap(pairs):
    counts = Counter()
    for (text_a, frame_a, a), (text_b, frame_b, b) in pairs:
        counts["pairs"] += 1
        counts["text"] += text_a == text_b
        counts["masked"] += frame_a == frame_b
        counts["entity"] += bool(a & b)
        counts["new_mention_in_counterpart"] += any(t in text_b for t in a)
    check(counts["text"] == counts["masked"] == counts["entity"] == 0)
    return counts


def dedup():
    # Load only prior, pinned synthetic source generators, never saved outputs.
    scripts = {}
    for name, pin in PRIOR.items():
        path = Path(__file__).resolve().with_name(name)
        check(sha256(path.read_bytes()) == pin)
        scripts[name] = runpy.run_path(str(path))
    first = scripts["holdout.py"]
    prior = first["existing"](first["SOURCE"])[0] + list(first["authored"]())
    prior.extend(scripts["holdout2.py"]["generate"]())
    check(len(prior) == 104)
    rows = generate()
    old = list(map(features, prior))
    new = list(map(features, rows))
    check({x["id"] for x in rows}.isdisjoint(x["id"] for x in prior))
    cross = overlap((a, b) for a in new for b in old)
    check(cross["new_mention_in_counterpart"] == 0)
    return dict(prior=len(old), current=len(new), within=overlap(combinations(new, 2)), cross=cross)


def summarize(rows):
    docs = Counter()
    mentions = Counter()
    for row in rows:
        text, ents = row["text"], row["entities"]
        labels = [(e["label"], text[e["start"]:e["end"]]) for e in ents]
        names = [value.replace("\n", "") for label, value in labels if label == "PER"]
        mentions.update(label for label, _ in labels)
        docs["documents"] += 1
        docs["codepoints"] += len(text)
        docs["no_target_span"] += not ents
        docs["line_break_anywhere"] += "\n" in text
        docs["line_break_inside"] += any("\n" in value for _, value in labels)
        docs["adjacent"] += any(a["end"] == b["start"] for a, b in zip(ents, ents[1:]))
        docs["repeated_exact_mention"] += len(labels) != len(set(labels))
        docs["repeated_name_ignoring_lf"] += len(names) != len(set(names))
    check(set(mentions) == set(LABELS.values()) and docs["no_target_span"] > 0)
    return dict(doc_counts=docs, mentions=mentions)


def artifacts():
    rows = generate()
    overlap(combinations(map(features, rows), 2))
    holdout = b"".join(encode(row) for row in rows)
    inputs = b"".join(encode(dict(id=row["id"], text=row["text"])) for row in rows)
    summary = encode(dict(documents=len(rows), new=summarize(rows),
                          format="python-codepoint-half-open-v1",
                          holdout_sha256=sha256(holdout), inputs_sha256=sha256(inputs)))
    return {"inputs.jsonl": inputs, "holdout.jsonl": holdout, "summary.json": summary}


def verify(dest, build=False):
    files = artifacts()
    check({name: sha256(data) for name, data in files.items()} == SEALED)
    if build:
        check(not dest.resolve().is_relative_to(Path(__file__).resolve().parents[1]))
        check(not dest.resolve().is_relative_to(Path("/workspace/ner-lab/lca").resolve()))
        os.umask(0o077)
        dest.mkdir(mode=0o700, parents=True, exist_ok=False)
        for name, data in files.items():
            with (dest / name).open("xb") as writer:
                writer.write(data)
    for name, data in files.items():
        check((dest / name).read_bytes() == data)
    return files


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("command", choices=("build", "verify", "dedup"))
    p.add_argument("--out", type=Path, default=DEST)
    args = p.parse_args()
    try:
        if args.command == "dedup":
            print(json.dumps(dedup(), sort_keys=True))
            return 0
        files = verify(args.out, args.command == "build")
        counts = json.loads(files["summary.json"])["new"]
        print(json.dumps(dict(counts=counts, sha256={k: sha256(v) for k, v in files.items()}),
                         sort_keys=True))
    except Exception:
        print("BLOCKED", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
