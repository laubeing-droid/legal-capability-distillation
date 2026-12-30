"""Independent synthetic evaluation. No predictors, training files or network."""
import argparse
import hashlib
import json
import os
import re
import runpy
import sys
import unicodedata
from collections import Counter
from itertools import combinations, product
from pathlib import Path

ROOT = Path("/workspace/ner-lab/r4")
TYPES = {"p": "PER", "o": "ORG", "a": "address"}
MARK = re.compile(r"【([pPoOa])([^【】]+)】")
GENRES = {"j": "judgment", "c": "contract", "l": "letter"}
PINS = {'dev': {'holdout.jsonl': '84ef7ee79287231610335acd434a450f3eea639c910d4c65e629e4229844d261', 'inputs.jsonl': '29fdc82cb5ac42ff79ece45651b41e1377d6f672c80203a63c100420d2790dfe', 'summary.json': 'a35436583784fdbbfa8cd16d85889498f5347dc8dc10e1f256b1f221cb661a58'}, 'blind': {'holdout.jsonl': '8ba48c93b2c1e941c388d5fb36881082c3ddf192783dc31bd644b1220d6a5937', 'inputs.jsonl': '4074b553cb260c8ca82badc82ee9d915eed57d23bb604179c21d225f11067afb', 'summary.json': '82ef3bc5e5feda1179446315bba9caf6ab298c95834e9c5f24a2be40f77c003e'}}

# One independently authored matter per line. Uppercase P and O mean keep.
DEV = """nj dental 本院认定，【o初荷口腔门诊部】未向【p邓嘉】说明义齿材料的区别，应退还多收的差价。
nj subway 【p蒋岳】进站时闸门已经合拢。监控未显示闸机在其通行时突然关闭，其索赔请求缺乏依据。
nj company 股东名册上虽有【p石小宁】的签字，但【o岩涧五金有限公司】并未向其发出临时会议通知。
nj desk 原告要求恢复的工位位于【a芳潼市桥西街五号创业楼三层】。该楼已拆除，原请求无法实际履行。
nj recusal 被告以书记员曾经接待过其来访为由申请回避。经审查，书记员【P唐瑞琳】仅办理了材料收转。
nj reversal 二审查明的事实与原审一致。补交的收据缺少对应的付款凭据，不足以推翻原判。
nc training 学员【p马静宜】须在第一次实操前领取护具。课程结束后，由【o晓帆职业技能培训学校】收回护具。
nc curtains 定做的隔音帘由承揽人送至【a梨舟市桐南路三巷九号西厅】，以【p段景和】确认的现场净高为准。
nc vets 寄养期间如须紧急救治，托管人可将宠物送至【o暖森动物医院】，诊疗凭据交还饲养人。
nc inventory 原材料按月盘点。余料足够再做一件成品的，受托方不得自行作为废料出售。
nc clinic 产后访视由【o青絮护理服务有限公司】安排，服务对象【p王荔】有权拒绝未经约定的拍摄。
nl campus 请【o芦汀实验中学】核查转学申请。家长【p谢璐】反映，学籍号栏已填写，系统仍提示缺少学生信息。
nl funds 【O石榴湾区人民法院】执行局收：申请人【p黄娅琪】已领到首笔执行款，请继续查找可供执行的设备。
nl license 本所律师【P柯乐】代【p乔丰】提出听证申请，拟撤销的许可关系其现有摊位的经营资格。
nl repair 我家水表移位后每月用量明显增加。请派员到【a蓉岫县花市巷九号院一幢东户】核查管线。
nl guarantee 来函询问保修卡是否必须加盖销售章。按随货条款，能出示有效购买凭证即可申请保修。
xj homonym 【p文静】在谈话时十分文静。证人【p薛浩然】对她是否当场拒签并无明确记忆。
xj tail ……此后才将旧票据撕毁。本院不采信【p汪林】关于原件一直由他保管的陈述。\n审判长【P聂晖】
xc research 【o鹭沼现代农业机械技术研究中心】（简称“【o鹭沼农研】”）负责试播，试验记录由【o鹭沼农研】保存两年。
xc customs 交付条件：DAP。收货地为【a宁汐市河滩新区杏花路\n十八号保税库三号门】，卸货费由买方承担。
xc stamp 样品确认单末栏按单位和姓名连排，格式为“【o镜原包装设计有限公司】【p尹健】”，须另附签字原件。
xl mixed Re: 退换件。请告知【p贾逸凡】，RMA 已获准，逆向运费由【o驰棠数码有限公司】承担。
xl welfare 社保卡申领回执的持卡人栏为【p罗\n倩】。我们核对过，申请人【p罗倩】没有委托他人领卡。
xl fragment ……仅办理收件，未作内容审查。此页为附件末页，前页如有缺失，请将全件退回。"""

BLIND = """nj tuition 【p任思远】仅试听一次便要求解除报名协议。【o明垣外语培训中心】未能证明其余课程已实际提供。
nj return 退回的快递虽由【p林梦洁】拆封，但内件缺少镜头。发货人提交的称重单未区分机身与配件，不能据以认定买方少退。
nj alley 原审勘验笔录记载，【a塔湾市柳堤巷九号】通往大街的另一条通道宽不足一米。被告封堵原通道妨碍相邻住户正常通行。
nj membership 业主大会作出决议时，【p孙康】尚未取得房屋所有权。本院对其撤销该次决议的请求不予支持。
nj ledger 合作账册由【o蒲阳餐饮管理有限公司】单方保管。经本院责令提交，该公司仍未提供原始进货凭证。
nj warrant 经审理查明，借据落款的“见证人”系【p苏冬梅】亲笔书写。双方并未就由【p苏冬梅】清偿债务达成合意。
nj citation 对被告提交的外文证书，原告仅对译文提出异议。双方此后确认译文无误，本院予以采纳。
nj permit 【O北荫区住房和城乡建设局】答复称不掌握预售许可档案，却未说明曾检索的范围。原告【p胡子涵】要求重新答复，理由成立。
nj misdirect 两名收货人均在【a瑞浦县南星镇石子街五号】经营。司机仅凭门牌卸货，未向指定收货人【p郑雪清】核对品名。
nj bid 中标通知书已经到达【o岭安道路养护有限公司】，招标人以内部预算尚待批准为由拒绝订约，有违诚信。
nj award 参赛规则规定只颁发一项团体奖，未约定奖金由队长个人取得。【p苗向东】代领款项后应向队员说明分配情况。
nj late 逾期付款违约金计至清偿之日。原审将已退还的货物价款计入基数，二审依法予以纠正。
nj bank 【o青汐商业银行股份有限公司西山支行】提供的监控显示，柜员已向取款人【p陆民】提示大额转账风险。
nj threat 被害人【p董怡】当庭辨认了被撕毁的欠条。该陈述与现场提取的纸张残片能够相互印证。
nj bench 因原合议庭成员调离，本院依法另行组成合议庭，审判长【P常晔】主持庭审。双方均未提出回避申请。
nc translation 乙方只需翻译正文，注释由【o开榆出版有限公司】编辑部另行整理。首次校样交【p曹菁】审阅。
nc farm 发包方应在播种前将位于【a泉港县松坪乡小路村西坡】的两块旱地交给【p聂松源】，连同现有机井一起移交。
nc wedding 婚礼当天由摄影师【p袁峰】带队拍摄。成片交付前，【o榕果婚庆工作室】不得将宾客照片用于店铺宣传。
nc tooling 模具费分两期支付。首次开模未达到双方确认的精度时，修模产生的人工费由加工方自行负担。
nc ballot 物业服务期限内，服务人负责清扫【a静澜市十里街十八号院】公共走廊，但不承担住户室内清洁工作。
nc generator 停电超过两小时的，【o蝶江机电租赁有限公司】应派出备用发电机，燃油由承租人【p陈玉翔】提供。
nc seminar 培训讲义的纸质版本由【p崔琴】编写。主办方如需把讲义改成网络课程，应另与【p崔琴】商定报酬。
nc tariff 用电量以总表读数为准。分表读数之和低于总表的差额，按各铺位当月实际用电量分摊。
nc consignment 旧书寄售期满无人购买的，【o栎阳旧书店】应通知寄售人取回。通知送达后十日内不另收保管费。
nc renovation 承包人不得拆改【a广汀市柳河路九十号二楼东户】的承重结构。现场负责人【p简明杰】应在施工前查验图纸。
nc mandate 委托人【p杜兰】授权【O泽群律师事务所】指派律师【P霍松】代为办理商标续展，授权不含转让商标的权利。
nc bakery 每批面粉抵达【a浅江市云北区杏仁街十二号后仓】后，由【o禾朵食品厂】留样一袋，保存至该批产品保质期届满。
nc childcare 接送服务仅限工作日。临时改变接送人的，须经家长【p梁星华】确认后方可将孩子交给来人。
nc ecommerce 商户自行承担促销折扣，平台不得将退款订单计入成交额，也不得就取消订单另收技术服务费。
nc lab 检测费用汇入【o南锦建材试验有限公司】的对公账户。试件编号由送样人【p潘心仪】填写，收样后不得调换。
nl clinic 致【o午桥市康顺医院】病案室：患者【p黎红梅】授权本人复制住院记录。申请表所列病历号已由窗口核实，烦请安排查阅。
nl evidence 我方委托人【p谭捷】在搬家途中遗失原购货发票，现请贵店协助查找电子存根，核实开票抬头。
nl benefit 【O川原县民政局】收：我弟弟【p沈嘉树】的救助申请已受理两个月。请告知还需补交哪些材料及预计处理时间。
nl venue 原定在会议室进行的现场协商改至争议房屋门口。请贵方代表于上午九时到【a鸣亭市长柳路十一弄四号】会合。
nl aircraft 关于旅客【p屈维】未能登机一事，请【o星原航空有限公司】保存值机柜台关闭前的排队录像及当日广播记录。
nl title 网签备案表将购房人【p林双】的姓氏录错，房款已全额支付。请贵司出具同意更正的书面意见。
nl receipts 附件中只有付款截图，没有收款回执。请向对方核实到账时间，并告知该笔款项能否抵扣尾款。
nl stock 贵司发来的货物不符合封存样品。【o墨泉纺织有限公司】已将其单独存放于【a棉川市工兴路五号南库】，请派员复检。
nl flood 【p滕斌】反映连日降雨后商铺地下室积水，现要求查阅排水设施维护记录。请在收到本函后先行安排抽水。
nl hearing 听证代理人由律师【P黄骁】变更为律师【P孙念青】，原提交的证据目录及质证意见维持不变。
nl payroll 来信询问离职后能否领取年度奖金。【o嘉荫园林工程有限公司】答复称仍在核算工程利润，尚未向任何职工发放。
nl marriage 核对结婚证字号时发现一处誊写差异。请【p汪竹】携证书原件到窗口办理，配偶【p何一帆】无须同时到场。
nl recycling 烦请收回放在【a堇泽市新桥路十六号社区活动室】的两台旧电脑。搬运前请当面确认硬盘已经拆下。
nl redemption 贵社既已接收退股申请，请书面说明退股款计算依据。分红部分与出资本金请分别列明，以便核对。
nl whistle 举报人【p孔亮】不同意在现场会上公布其姓名。请将载有个人信息的附件单独保管，不随会议通知印发。
xj conflict 原告【p高明】称，被告的修理手法并不高明，反造成机芯二次损坏。其提交的拆机照片不足以证明拆卸时间。
xj truncated ……据此认定系实际控制人。至于余下两笔货款，【p贾文彬】已在另案中主张。\n审判员【P彭运祥】\n书记员【P曹蓉】
xj acronym 【o平泉湾国际水产品冷链物流有限公司】（下称【o平湾冷链】）主张货损发生在装船前。仓单表明【o平湾冷链】于装船后才接手保管。
xj mixed 证人【p孔欣】提到的“DELIVERED”只是系统状态。签收栏显示的姓名为【p莫\n文清】，与下单人不一致。
xj attachment 本院在合同附页找到一行连写的文字“【o如丘服装厂】【p盛雪】代收”。【p盛雪】并非该厂出纳，现有材料亦不能证明其有收款权限。
xc annual 【o双涧再生资源综合利\n用有限责任公司】简称“【o双涧再生】”。旧电池回收记录由【o双涧再生】按月移交，不得只报年度总量。
xc site 货物交给现场负责人后方算交付。Site B 的卸货地址为【a石箐市高新园区复林路二十八号\n四栋北侧货梯口】。
xc duplicate 乙方两名股东同名，均为【p钟涛】。本协议所称出资人仅指以设备出资的【p钟涛】，货币出资人另行签约。
xc blank ……按原报价结清。空白处作废，手写补充条款须另附双方确认页，与本页一并装订。
xc cable 开户名称及装机人依次为【o柏溪会展服务中心】【p向飞】。宽带安装地限于【a桂泽市河西区经纬街六号展馆二层】。
xl account Subject: 更改收件人。联系人【p安宁】已离职，请删除其邮件地址。附件标题“维护社区安宁”保持原样。
xl school 转学证明将监护人写作【p吕雪莲】，实际应为【p吕雪琴】。请【o平禾县河口镇中心小\n学】在学籍号不变的前提下更正。
xl adj 委托书末行把单位与签字人连写成“【o安鲤家政服务部】【p梅笑】”。能否请【p梅笑】本人确认授权范围？
xl net ……补偿款已到账。\n异议接收地址：\n【a白岩市春耕区东丰路一百二十号丁座七层】\n仅限工作日递交材料。
xl order 请问订单备注中的“顺利”究竟是祝语，还是指定了收件人？目前只能看到“祝交接顺利”，没有姓名栏。"""

def require(condition):
    if not condition:
        raise ValueError("assessment blocked")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(row):
    return json.dumps(row, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode() + b"\n"


def records(split):
    source = DEV if split == "dev" else BLIND
    rows = []
    for i, line in enumerate(re.split(r"\n(?=[nx][jcl] )", source), 1):
        kind, scene, body = line.split(" ", 2)
        genre = GENRES[kind[1]]
        level = {"n": "natural", "x": "challenge"}[kind[0]]
        text, entities, pos = "", [], 0
        for marker in MARK.finditer(body):
            tag, surface = marker.groups()
            require(surface == surface.strip() and surface)
            text += body[pos:marker.start()]
            a = len(text)
            text += surface
            entities.append(dict(start=a, end=len(text), label=TYPES[tag.lower()],
                                 action="keep" if tag.isupper() else "mask"))
            pos = marker.end()
        text += body[pos:]
        require(text and not set("【】\r").intersection(text))
        rows.append(dict(id=f"r4-{split}-{i:03}", group=f"{level}/{genre}/{scene}",
                         text=text, entities=entities))
    return rows


def features(row):
    def norm(s):
        return re.sub(r"\s+", "", unicodedata.normalize("NFKC", s).casefold())
    raw, spans = row["text"], set()
    masked = raw
    for e in reversed(row["entities"]):
        a, b = e["start"], e["end"]
        spans.add(norm(raw[a:b]))
        masked = masked[:a] + "#" + masked[b:]
    return norm(raw), norm(masked), spans


def check_pairs(pairs):
    count = 0
    for (x, a, p), (y, b, q) in pairs:
        require(x != y and a != b and not p.intersection(q))
        count += 1
    return count


def artifacts(split):
    rows = records(split)
    stats = Counter()
    groups, levels, genres, labels, actions = [Counter() for _ in range(5)]
    require(len({row["group"] for row in rows}) == len(rows))
    for row in rows:
        level, genre, _ = row["group"].split("/")
        levels[level] += 1
        genres[genre] += 1
        groups[level + "/" + genre] += 1
        text, ents = row["text"], row["entities"]
        stats["documents"] += 1
        stats["codepoints"] += len(text)
        stats["negative"] += not ents
        stats["newline"] += "\n" in text
        stats["adjacent"] += any(a["end"] == b["start"] for a,b in zip(ents, ents[1:]))
        stats["internal_lf"] += any("\n" in text[e["start"]:e["end"]] for e in ents)
        end = 0
        for e in ents:
            require(end <= e["start"] < e["end"] <= len(text))
            end = e["end"]
            labels[e["label"]] += 1
            actions[e["action"]] += 1
    require(levels == (dict(natural=16, challenge=8) if split == "dev" else dict(natural=45, challenge=15)))
    require(genres == {k: len(rows)//3 for k in GENRES.values()})
    require(set(labels) == set(TYPES.values()) and set(actions) == {"keep", "mask"})
    stats["pairs"] = check_pairs(combinations(map(features, rows), 2))
    gold = b"".join(map(encode, rows))
    inputs = b"".join(encode(dict(id=r["id"], text=r["text"])) for r in rows)
    summary = encode(dict(counts=stats, labels=labels, actions=actions, groups=groups,
                          holdout_sha256=digest(gold), inputs_sha256=digest(inputs)))
    return {"holdout.jsonl": gold, "inputs.jsonl": inputs, "summary.json": summary}


def verify(split, dest, build):
    files = artifacts(split)
    checks = {k: digest(v) for k,v in files.items()}
    require(checks == PINS[split])
    if build:
        require(not dest.resolve().is_relative_to(Path(__file__).resolve().parents[1]))
        require(not dest.resolve().is_relative_to(Path("/workspace/ner-lab/lca").resolve()))
        os.umask(0o077)
        dest.mkdir(mode=0o700, parents=True, exist_ok=False)
        for name, data in files.items():
            with (dest / name).open("xb") as stream:
                stream.write(data)
    for name, data in files.items():
        require((dest / name).read_bytes() == data)
    return dict(summary=json.loads(files["summary.json"]), sha256=checks)


def dedup(split):
    prior = Path(__file__).resolve().parents[1]/"ner"
    scripts = []
    for file, pin in [
        ("holdout.py","9598c67eb6832b616028a7307271d6146f6be400b978b2d2b50a7146663e92b9"),
        ("holdout2.py","9fbea78de83ba0e01c1a1a590617611715cfabd6354c681d0940b9f2627a1fcb"),
        ("holdout3.py","a784ae24cb45bdfc0a8b2aa22298da1f25b5cd5f1ce822a11878a641ff07d9aa")]:
        require(digest((prior/file).read_bytes()) == pin)
        scripts.append(runpy.run_path(str(prior/file)))
    h1,h2,h3 = scripts
    old = h1["existing"](h1["SOURCE"])[0]+list(h1["authored"]())+h2["generate"]()+h3["generate"]()
    require(len(old)==134)
    current = list(map(features,records(split)))
    pairs = check_pairs(product(current, map(features,old)))
    cross = check_pairs(product(current,map(features,records("dev")))) if split=="blind" else 0
    return dict(prior=pairs, dev=cross, within=check_pairs(combinations(current,2)))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("operation", choices=("build", "verify", "dedup"))
    cli.add_argument("split", choices=("dev", "blind"))
    cli.add_argument("--out", type=Path)
    args = cli.parse_args()
    try:
        if args.operation == "dedup":
            result = dedup(args.split)
        else:
            result = verify(args.split, args.out or ROOT / args.split, args.operation == "build")
    except Exception:
        print("BLOCKED", file=sys.stderr)
        return 2
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
