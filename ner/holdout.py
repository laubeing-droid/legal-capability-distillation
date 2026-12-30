"""Independent, offline synthetic evaluation data. No model or training imports."""
import argparse
import hashlib
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path("/workspace/ner-lab")
SOURCE = ROOT / "lca"
DEST = ROOT / "holdout"
COMMIT = "d00f7a3f72add414946a770724993a7ca4ad2f58"
GOLD_SHA = "f785047e4927cccf54537349c47882c6d06285e605d333c9d0878839aad2c8d6"
INPUT_SHA = "c0cf6e08ced7fb2e316257467720cf324e4b3569bea1379ecab636b2a7303f68"
FIXTURES = "eval/fixtures/v42-synthetic"
PINS = {
    "eval/README.md": "2c434402afcb8edaf3aafd16420cb027d1b2978497d7f76c9eb409050774f48f",
    FIXTURES + ".jsonl": "9916ed807f73aa068d501d7e049a9f486676281a4c5b45f19d3b8d7122748a55",
    FIXTURES + ".manifest.json": "1e1b1434e63d76ef74b3971436bfd71c9d5b7c05894e8c12b13f51bee41d5650",
}
MAPPING = {"person": "PER", "org": "ORG", "location": "address"}
TAGS = {"P": "PER", "O": "ORG", "A": "address"}
LABELS = tuple(TAGS.values())
IGNORED = {"date", "role", "contact", "project", "id"}
MARK = re.compile(r"【([POA])\|([^【】]+)】")
# Authored independently of the teacher, its predictions and the training stream.
# Every item stands on its own. Brackets mark one complete mention, including
# any real embedded LF. Never log the literal strings below.
SAMPLES = (
    ("lease-handover", "退租那天下午，【P|边岚】把两把钥匙交给了门卫。房东在结清单上另写了一句，位于【A|绛湖市望潮区雨禾街十七号二楼】的屋子还要查一次水表。"),
    ("labor-record", "考勤表的最后一行连在了一起，原件上印的是“用工单位及经办人　【O|怀风焊材有限公司】【P|裴云舟】”。这行字下面没有工人的签名。"),
    ("homonym-deposit", "收款人【P|陶絮】与借条上的保证人【P|陶絮】只是同名。一个在柜台当班，另一个当时在外地出差，不能共用一份询问笔录。"),
    ("postal-label", "二次邮寄时，请依照变更确认书填写收件栏。\n【A|琉泉市临港区溪畔路\n二十九号乙座三室】\n【O|灯湾海事服务中心】收，原邮编作废。"),
    ("will-witnesses", "遗嘱末页留给见证人的空格过窄，两处签字紧挨着。经放大，依次可辨为【P|谭荻】【P|章予恩】，中间没有涂改痕迹。"),
    ("contract-succession", "承租主体换成了【O|时雨织造有限公司】，旧章却一直没有封存。催款函仍寄给【O|溪桥丝业合作社】能否产生催告效力，需另行核实。"),
    ("medical-record", "病案首页把患者的姓名拆到了两行，第一栏为“【P|钟离\n若棠】”。请【O|花舫市和润医院】提供未裁边的扫描件，勿将两行当成两人。"),
    ("permit-renewal", "续证审查只涉及仓库。生产车间在【A|闻川市北滩区罗衣巷六号】，仓库在【A|闻川市北滩区罗衣巷八号】，两处分别编号查验。"),
    ("software-license", "没有证据表明试用许可包含再分发权。对方提交的网页快照仅显示版本号，下载按钮旁也没有授权期限。"),
    ("inspection-log", "现场照片背面标注“【A|溯原县藤桥镇塘岸村七组四号】【P|秦琢】家西墙”。记录人说明，照片拍的是相邻围墙，并非争议房屋本体。"),
    ("equity-transfer", "让与人【P|施放】在股东会上明确反对追加出资。会后，【P|施放】只在签到页签字，未在增资决议上表决。"),
    ("copyright-attribution", "画册扉页署名为【P|罗洵】，版权页列【O|百穗图书工作室】为策划方。排印合同写的是包干报酬，没有列明插画改编权的归属。"),
    ("carrier-receipt", "运单收货栏折行如下。\n【O|石堤冷链运\n输有限责任公司】\n【A|岚浦市沙滨区南库路九号三号库】\n司机称实际卸货地点在厂区外。"),
    ("arbitration-objection", "被申请人提出，合同只约定了仲裁地点，未选定机构。收到补充协议原件之前，请暂缓在答辩中承认仲裁条款有效。"),
    ("guardian-notice", "监护人一栏的签名是【P|关绍宁】。学校昨日补交了【P|关绍宁】亲笔写的接送说明，两处签名中的末字笔画差异较大。"),
    ("consumer-refund", "客服说退费已经原路退回，可到账通知上的付款方是【O|柏舟票务服务有限公司】。请比对订单编号，别把这笔钱冲抵另一场演出的票款。"),
    ("land-survey", "四至图将【A|玉汀县飞霞乡观澜村二组十四号】圈入征收范围，但勘测底表没有该户。复议申请由户主【P|郭闻笛】提出。"),
    ("mortgage-priority", "抵押权登记在先，租赁合同落款在后。现有卷宗缺少交付记录，尚不能确定承租人何时开始占有房屋。"),
    ("auction-remittance", "竞买须知要求买受人本人转账。【P|嵇澄】解释说，保证金由姐姐代交，汇款附言中的“【P|嵇澄】”是柜员按其要求补录的。"),
    ("wage-arrears", "工资确认单被装订线遮去一角，签收栏仍看得清“【P|闻\n栩】”。财务称已付现金，却拿不出相应日期的支出凭单。"),
    ("bank-setoff", "我方收到【O|杏泽农村商业银行股份有限公司南岸支行】的扣划通知后，核过两次账。保函项下的保证金单独列账，未计入普通存款。"),
    ("environment-review", "采样点从【A|怀汐市澄湾路一号泵站北门】移到了【A|怀汐市澄湾路五号排水口】。两张记录均由【O|昼川环境检测所】出具，不能据此推断样品相同。"),
    ("registry-merge", "登记回执上的两行字连排成“转出【O|白苇工程咨询有限公司】【O|倚山勘测设计院】接收”。应调阅变更申请，查明究竟转移了哪些档案。"),
    ("online-hearing", "远程庭审开始后，屏幕上同时出现两位“【P|季棠】”。书记员要求证人【P|季棠】先退出会议，代理人【P|季棠】继续在线。"),
    ("rescission-period", "通知于六月七日晚进入约定邮箱，次日上午才被打开。双方约定的异议期间按自然日计算，期间末日恰逢节假日。"),
    ("property-repair", "据维修派工单，【O|风鸢物业管理有限公司】于雨停后到达【A|叶汀市归雁路十二号西院\n四幢一单元五层】。漏水点在公共管井内。"),
    ("shipping-loss", "船舶检验意见由【O|月港公估事务所】出具，附件签字栏却印着“【O|月港公估事务所】【P|商闻秋】”。先核对签字人当时的执业范围。"),
    ("evidence-preservation", "封条上没有案号，只有“暂存于【A|星芦市枫沚区新港街八号负一层档案室】”一行蓝字。申请人要求当场清点并另制封存目录。"),
    ("marital-property", "离婚协议写明，车位归【P|白沅】使用，管理费也由【P|白沅】负担。至于车位能否单独过户，双方没有约定。"),
    ("insolvency-claim", "债权申报表夹着一份抬头断行的发票，购方全称为【O|月栈精密仪器\n股份有限公司】。该笔运费在对账单中已冲回。"),
    ("title-registration", "变更前的房屋坐落为【A|灯屿县浅石街三巷十一号】。根据门牌换发证明，【A|灯屿县浅石街三巷十一号】现已编入相邻院落。"),
    ("criminal-appeal", "上诉书末页的代书人【P|储听荷】没有参加原审。辩护人认为讯问录像在换盘时中断，请求核实随后那页笔录的形成时间。"),
    ("surety-scope", "手写的担保金额只有大写，没有小写。保证期间旁的空白处盖有指印，尚无证据证明该处文字是在签字前填入的。"),
    ("construction-payment", "预算书曾由【O|墨汀造价咨询中心】退回修订。承包人把修订稿邮到【A|轻舟市秋池路五十七号甲楼】，收件人【P|慕容汐】并未参与结算。"),
    ("trade-secret", "卷内仅有一次导出日志，操作员栏显示【P|简迟】。原单位【O|循野新材有限公司】未说明该账号是否由项目组轮值使用。"),
    ("translation-affidavit", "译员在骑缝处签为【P|尹\n尔澈】，在末页又完整签作【P|尹尔澈】。两页均有【O|青陌翻译社】的校对章。"),
    ("estate-trust", "录音里说的“老宅”可能指【A|丹榭市舟巷九号】，也可能指后购的公寓。受托人【P|魏栖】没有在财产清单中列出任一门牌。"),
    ("charity-inventory", "清点表按“捐赠方、接收地”两栏排版，转成纯文本后连成了“【O|青柘助学基金会】【A|云扉县溪岬镇石埠村五组二号】”。这批书尚待签收。"),
    ("service-fee", "委托书没有约定按件收费。即便把第一次谈话视为咨询，后续三次补充说明是否另行计费，仍须结合付款凭证判断。"),
    ("patent-inventor", "发明人名单漏列了【P|祖遥】，补正申请由【O|鹭笛研究院】提出。卷内实验记录中有两处“【P|祖遥】”的手签，时间均早于申请日。"),
)


def require(condition):
    if not condition:
        raise ValueError("holdout validation failed")


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def dump(row):
    return json.dumps(row, ensure_ascii=False, separators=(",", ":"),
                      sort_keys=True, allow_nan=False).encode("utf8") + b"\n"


def authored():
    for i, (scene, marked) in enumerate(SAMPLES, 1):
        text, entities, pos = "", [], 0
        for m in MARK.finditer(marked):
            text += marked[pos:m.start()]
            start = len(text)
            text += m[2]
            entities.append(dict(start=start, end=len(text), label=TAGS[m[1]]))
            pos = m.end()
        text += marked[pos:]
        require("【" not in text and "】" not in text)
        yield dict(id=f"new-{i:03}", group="new/" + scene, text=text, entities=entities)


def existing(source):
    blobs = {}
    for name, pin in PINS.items():
        blob = (source / name).read_bytes()
        require(digest(blob) == pin)
        blobs[name] = blob
    manifest = json.loads(blobs[FIXTURES + ".manifest.json"])
    raw = blobs[FIXTURES + ".jsonl"]
    records = [json.loads(line) for line in raw.splitlines()]
    by_id = {d["id"]: d for d in records}
    core, challenge = map(set, (manifest["gold_core_docs"], manifest["adversarial_docs"]))
    require(not (core & challenge) and core | challenge == set(by_id))
    require(len(by_id) == len(records) == len(manifest["docs"]) == 27)
    divergent = []
    categories, mapped, excluded = Counter(), Counter(), Counter()
    out = []
    for i, record in sorted(by_id.items()):
        canonical = json.dumps(record, sort_keys=True, ensure_ascii=False).encode("utf8")
        if digest(canonical) != manifest["docs"][str(i)]:
            divergent.append(i)
            continue
        if record["lang"] != "zh":
            require(record["lang"] == "en")
            excluded["non_zh"] += 1
            continue
        text = record["text"]
        entities = []
        for e in record["entities"]:
            category = e["category"]
            categories[category] += 1
            require(category in MAPPING or category in IGNORED)
            surface = e["surface"]
            require(surface and surface in text)
            if category not in MAPPING:
                continue
            for m in re.finditer(re.escape(surface), text):
                entities.append(dict(start=m.start(), end=m.end(), label=MAPPING[category]))
                mapped[category] += 1
        group = "lca/core" if i in core else "lca/challenge"
        out.append(dict(id=f"lca-{i:03}", group=group, text=text,
                        entities=sorted(entities, key=lambda x: x["start"])))
    require(divergent == [103, 108] and len(out) == 19)
    return out, dict(commit=COMMIT, source_sha256=PINS, declared_revision=manifest["revision"],
                     revision_matches_file=manifest["revision"] == digest(raw),
                     canonical_matches=len(records)-len(divergent), excluded_bad_ids=divergent,
                     other_exclusions=excluded, included_annotations=categories,
                     mapped_mentions=mapped, mapping=MAPPING)


def spans(entities, text):
    require(type(entities) is list)
    end = 0
    keys = []
    for e in entities:
        require(set(e) == {"start", "end", "label"})
        a, b, label = e["start"], e["end"], e["label"]
        require(type(a) is int and type(b) is int and label in LABELS)
        require(end <= a < b <= len(text) and text[a:b].strip() == text[a:b] != "")
        keys.append((a, b, label))
        end = b
    return keys


def profile(rows):
    docs, mentions = Counter(), Counter()
    for r in rows:
        text = r["text"]
        keys = spans(r["entities"], text)
        mentions.update(t for _, _, t in keys)
        pieces = [(t, text[a:b]) for a, b, t in keys]
        docs["documents"] += 1
        docs["codepoints"] += len(text)
        docs["no_target_span"] += not keys
        docs["adjacent"] += any(y[0] == x[1] for x, y in zip(keys, keys[1:]))
        docs["line_break_anywhere"] += "\n" in text
        docs["line_break_inside"] += any("\n" in s for _, s in pieces)
        docs["repeated_exact_mention"] += len(pieces) > len(set(pieces))
        names = [s.replace("\n", "") for t, s in pieces if t == "PER"]
        docs["repeated_name_ignoring_lf"] += len(names) > len(set(names))
    return dict(doc_counts=docs, mentions=mentions)


def regenerate(source):
    external, provenance = existing(source)
    new = list(authored())
    rows = external + new
    require(len(set(r["group"] for r in new)) == len(new) >= 30)
    require(len(set(r["id"] for r in rows)) == len(set(r["text"] for r in rows)) == len(rows))
    # Exclude template copies even when their entity surfaces differ.
    require(len({MARK.sub("<entity>", m) for _, m in SAMPLES}) == len(SAMPLES))
    for r in rows:
        require(set(r) == {"id", "group", "text", "entities"} and r["text"])
    fresh = profile(new)
    require(all(fresh["doc_counts"].values()) and set(fresh["mentions"]) == set(LABELS))
    corpus = b"".join(map(dump, rows))
    inputs = b"".join(dump(dict(id=r["id"], text=r["text"])) for r in rows)
    require(digest(corpus) == GOLD_SHA and digest(inputs) == INPUT_SHA)
    summary = dict(lca_source=provenance, lca=profile(external), new=fresh,
                   documents=len(rows), holdout_sha256=digest(corpus),
                   inputs_sha256=digest(inputs), format="python-codepoint-half-open-v1")
    return rows, {"holdout.jsonl": corpus, "inputs.jsonl": inputs, "summary.json": dump(summary)}


def verify(source, dest, build=False):
    rows, files = regenerate(source)
    if build:
        require(not dest.resolve().is_relative_to(source.resolve()))
        require(not dest.resolve().is_relative_to(Path(__file__).resolve().parents[1]))
        os.umask(0o077)
        dest.mkdir(mode=0o700, parents=True, exist_ok=False)
        for name, data in files.items():
            with (dest / name).open("xb") as stream:
                stream.write(data)
    for name, data in files.items():
        require((dest / name).read_bytes() == data)
    return rows, json.loads(files["summary.json"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("build", "verify"))
    p.add_argument("--source", type=Path, default=SOURCE)
    p.add_argument("--out", type=Path, default=DEST)
    args = p.parse_args()
    try:
        _, summary = verify(args.source, args.out, args.action == "build")
    except Exception:
        print("BLOCKED: holdout input, schema, checksum or output mismatch", file=sys.stderr)
        return 2
    print(json.dumps(summary, ensure_ascii=True, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
