"""S1 second sealed synthetic holdout. Standard library only, no teacher or training imports."""
import argparse
import hashlib
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path

DEST = Path("/workspace/ner-lab/holdout2")
SEALED = {
    "inputs.jsonl": "0658823b27fa86a09904957e50c9863a8d9ebc78a63ce035d7ab168951d9c9a0",
    "holdout.jsonl": "a24807d422749ed635309ed9d767670cd83164e0e2ce6e2f1b2d03a75325d4ce",
    "summary.json": "02a06ca38b0ca47cb335ba06117b1f2305395af024b92f16dfb80ff94ca0263b",
}
LABELS = {"人": "PER", "机": "ORG", "址": "address"}
MENTION = re.compile(r"〔([人机址])·([^〔〕]+)〕")
# Synthetic originals. Brackets are annotations and are removed during compilation.
# No labels, text, spans, or model outputs are printed by this program.
CONTRACT = (
    ("prototype", "样机在借用期间仍归〔机·蔚川光学仪器厂〕所有。未经该厂书面同意，试用人〔人·沈弥〕不得拆除铅封，也不得将样机移出〔址·荻泉市朝露路八号中试楼五层〕。"),
    ("orchard", "头茬鲜果由〔人·孟怀素〕自行采收。果筐交到〔址·梧照县竹影镇岚圩村一组东场〕后，〔机·绮谷果品购销合作社〕应在当日过秤，过秤前的损耗由〔人·孟怀素〕承担。"),
    ("music-score", "委约曲目只供本季巡演使用。节目册应在曲名下方标出作曲者〔人·夏恩禾〕的姓名，场次增加的，须另行取得〔人·夏恩禾〕同意。"),
    ("quality-holdback", "双方同意从每期进度款中暂扣百分之三作为质量保证金。缺陷责任期届满后还有争议的，仅暂缓返还与争议项目相当的部分。"),
    ("testing", "附件二　送检和复样\n受检方应留存同批次封样两份，一份交〔机·荷关市轻工产品质量检验\n检测中心〕，另一份由技术负责人〔人·郎铎〕保管。"),
    ("painting-loan", "展品借出方为〔机·隅光美术馆〕。作品须由专车送抵〔址·连琥市玉桥区晴萝街二号甲馆〕，撤展后三日内按原包装运回〔机·隅光美术馆〕。"),
    ("nursing", "每周三、周六上门照护，服务地点为〔址·暮云市方坪区远树巷三号\n六幢九〇一室〕。受照护人〔人·瞿秋然〕如需临时住院，可由其女儿〔人·瞿霏〕代办暂停手续。"),
    ("advertising", "户外屏幕上同时显示两家主办单位的，排列次序固定为“〔机·松塔文化传播有限公司〕〔机·静波体育发展有限公司〕”，字号相等，不设主次标题。"),
    ("cold-storage", "库温低于约定下限时，保管方须先将报警截图发给存货人指定的〔人·祝成荫〕。若半小时内联系不上〔人·祝成荫〕，可以先将货物转入备用冷库。"),
    ("boat-repair", "船东授权〔人·费景初〕核定坞修增项。修船方凭〔人·费景初〕与驻厂监理共同签署的增项单结算，口头指令不作为增加价款的依据。"),
    ("archiving", "项目结束当日，影像盘与校验清单一并交接。签收页按单位、接收人顺序填写，附页签章栏已载“〔机·嶂岭档案服务有限公司〕〔人·梅韵清〕”。"),
    ("currency", "报价单中的外币金额仅供比价。开票及付款均使用人民币，折算日如无当日中间价，取前一个公布日的中间价。"),
    ("revenue", "夜间场地收入由〔机·朝槿演艺经纪有限公司〕代收。每月第五个工作日前，该公司须向合伙人〔人·史\n墨云〕交付逐场销售明细及退款流水。"),
    ("waterworks", "供水界面以〔址·知桃县盐池乡栗溪村四号渠首泵房〕外的总阀为界。总阀至村内各户之间的管线，由〔机·栗溪村用水户协会〕安排冬季排空。"),
    ("guaranteed-return", "为免争议，双方确认回购权只由〔人·金澜〕本人行使。〔人·金澜〕应将载明拟售份额的通知送达〔址·漪津市铸云区雪松大道一百零六号东塔十二楼〕。"),
)
LETTER = (
    ("accounting", "致〔机·山樾账务咨询事务所〕\n贵所随函退回的账簿少了三月的总账。烦请经手人〔人·庄稚川〕核对移交记录，找到后径送〔址·泉璧市长堤街七号财务室〕。"),
    ("postal-correction", "更正函：上月告知的取货点已撤销，请改派车辆到〔址·竹垣市安曲区禾田路廿一号〕。到了〔址·竹垣市安曲区禾田路廿一号〕再联系驻场人员，不要在原址等候。"),
    ("conflict", "贵方拟委托的代理人〔人·闵弦〕曾代表对方参加本项目谈判。为便于审查利益冲突，请说明〔人·闵弦〕当时能否接触内部报价，并随函附原授权书。"),
    ("legal-aid", "〔机·桃涧县法律援助中心〕已就来信登记。您提及的两位当事人虽均名为〔人·莫雨桐〕，但现有申请表只随附了一人的材料，请另一位〔人·莫雨桐〕单独补交。"),
    ("sample-return", "贵方寄来的六件试样中有两件在开箱前已经破损，我们拒绝将破损原因写成试验消耗。随信奉还未启封的四件，望签收。"),
    ("retirement", "敬请调阅原职工〔人·卢萤〕办理工龄认定时提交的招工名册。原用人单位〔机·井蜓市第二\n搪瓷厂〕已注销，清算组答复名册未随资产一并移交。"),
    ("insurer-notice", "本所接受〔人·云弘远〕委托，通知贵司暂停向修理方直接支付保险金。经查，送修委托书中的“〔人·云弘远〕”三字系接车员代签，委托人从未授权其代收款项。"),
    ("neighbor", "关于增设排烟管的意见\n我居住在〔址·榆汊市绘桥街二弄九号南楼三层〕，厨房外墙已有裂缝。请施工队在钻孔前与楼下住户〔人·车清婉〕共同查看并留影。"),
    ("charter", "答复贵会六月来函。按章程，〔机·赤霁市古籍修复学会〕的理事补选须经会员大会表决。〔人·辛\n之默〕虽已获推荐，目前仍无权以理事身份对外签约。"),
    ("storage-order", "依委托书列明的顺序，请先把证物送至〔址·玄贝县澄池镇银浦路\n十九号西楼底层〕。门牌后写的〔人·毛芝〕是值守人员，另有专人负责开箱。"),
    ("business-reply", "本公司从未开设面向个人的理财账户。贵函所附付款二维码已失效，仅凭这张截图无法核对商户号，请补充支付平台出具的电子回单。"),
    ("clerk-inquiry", "来函称送达人不认识签收者。我们核对当日轮班表后确认，值班人员是〔人·韦湄〕、〔人·丘晓桥〕，签收本把二人的姓名连写成了“〔人·韦湄〕〔人·丘晓桥〕”。"),
    ("asset-auction", "〔机·金岫拍卖有限公司〕敬启：受让方已付清尾款，贵司仍将设备列入下期拍卖目录。我方请求撤回该条目，并由〔机·金岫拍卖有限公司〕向已报名者解释。"),
    ("amend-principal", "授权变更通知\n自本函到达之日起，原代表〔人·施蓉莘〕不再经手提单。今后的交单联系人为〔人·万俟昭〕，文件封面请注明“〔机·逐浦货运代理有限公司〕〔人·万俟昭〕收”。"),
    ("works-stop", "贵方在〔址·陶镜市鸣榆区霞溪街十八号后院〕擅自加装的升降机，已妨碍消防车转弯。请在收到本函后五日内提交拆除方案，抄送〔机·鸣榆区栖鹿街道办事处〕。"),
)
JUDGMENT = (
    ("rescission", "本院判决如下：解除原告〔人·程岁华〕与被告〔机·栖崖健身服务有限公司〕订立的年卡服务合同。被告于判决生效之日起十日内退还〔人·程岁华〕未消费的预付款。"),
    ("adoption", "经审理查明，收养登记时〔人·许荀〕年仅四岁，之后长期随养父母在〔址·鹿畦市秀溪区瓦雀街五号〕共同生活。证人关于生父曾接回〔人·许荀〕抚养的陈述无其他材料印证。"),
    ("agency-authority", "合同末尾的圆章虽可辨出〔机·寒杉地质勘察院〕全称，但盖章处在收件人一栏。仅凭该印迹，尚不足以认定〔机·寒杉地质勘察院〕作出担保的意思表示。"),
    ("address-confusion", "原判所列〔址·东弦县麦岚镇上团村九组十二号〕与本案标的并非同一房屋。依附图所示，应将腾退范围更正为〔址·东弦县麦岚镇上团村九组二十一号〕院内东厢房。"),
    ("appeal-fee", "二审案件受理费减半收取，由上诉人负担。上诉人预交费用超过应负担部分，依法予以退还。本判决为终审判决。"),
    ("tender", "评标人员回避名单中列有〔人·雷雨舒〕。被上诉人主张参加评审的是另一名〔人·雷雨舒〕，却未能提交该人的聘任文件或到场登记，故本院对该项抗辩不予采信。"),
    ("trust-account", "对于被告所称款项系暂时代管一节，本院注意到，转账对方为〔机·璇螺社区养老服\n务中心〕，而存款利息一直由被告个人支取。两笔利息应一并返还。"),
    ("worker-status", "〔人·应临〕按完成件数领取报酬，生产工具由其自行购置。现有证据不能证明〔机·柳幕竹器加工厂〕对〔人·应临〕实施日常考勤，双方不具有人身从属性。"),
    ("cross-examination", "质证时，原告认可附件上的签名系其所写，但称正文字迹为事后补填。鉴定机构未能确定墨迹形成先后，由此产生的不利后果应由主张补填的一方承担。"),
    ("eviction", "被告〔人·匡逸舟〕虽已将个人物品搬离，仍将车辆停放于〔址·鸿澈市列星路二十二号\n地下二层乙区十号车位〕。该车位亦在买卖合同约定的交付范围内，被告应予腾退。"),
    ("defamation", "涉案帖文直接指称〔人·卓意安〕伪造学历，并附其任职单位〔机·渚枫职业技术学校〕的工作照。即使文中省略了姓氏，熟悉该校情况的读者仍能辨认出〔人·卓意安〕。"),
    ("sale-broker", "居间协议甲方栏只有“〔机·夕汀置业顾问有限公司〕〔人·严春枝〕”一行打印文字。〔人·严春枝〕是否代表公司签约，还应结合看房记录及佣金收取情况判断。"),
    ("injury", "上诉人提出损伤发生于赛前。急诊记录显示，〔人·关\n临沧〕入院时间距比赛结束不足半小时。结合比赛录像，本院确认〔人·关临沧〕系在本次比赛中受伤。"),
    ("design-right", "比对可见，两款灯具底座的弧度、支架转折位置均有明显区别。普通消费者从正面即可观察到上述差异，原审关于整体视觉效果的判断并无不当。"),
    ("relocation", "安置协议约定的商铺坐落于〔址·皎帆市望岭区铜枝街三十九号一层〕。第三人〔机·南鹭便利店有限公司〕承租该铺在后，其向出租人支付的装修款不得从应付给〔人·祁南乔〕的补偿款中扣除。"),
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
    skeletons = set()
    for genre, items in (("contract", CONTRACT), ("letter", LETTER), ("judgment", JUDGMENT)):
        for case, marked in items:
            skeleton = re.sub(r"\s+", "", MENTION.sub("#", marked))
            check(skeleton not in skeletons)
            skeletons.add(skeleton)
            text, entities = compile_one(marked)
            verify_bio(text, entities)
            rows.append(dict(id=f"s1b-{len(rows)+1:03d}", group=f"new/{genre}-{case}",
                             text=text, entities=entities))
    check(len(rows) == 45)
    for key in ("group", "id", "text"):
        check(len({re.sub(r"\s+", "", r[key]) for r in rows}) == len(rows))
    return rows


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
    check(set(mentions) == set(LABELS.values()) and all(docs.values()))
    return dict(doc_counts=docs, mentions=mentions)


def artifacts():
    rows = generate()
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
    p.add_argument("command", choices=("build", "verify"))
    p.add_argument("--out", type=Path, default=DEST)
    args = p.parse_args()
    try:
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
