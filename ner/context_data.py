"""Training queries for one S1 follow-up. No labels. Only actual teacher responses supervise."""
import random
import sys
import time
import resource
from pathlib import Path
import numpy as np
from teacher import save,sha,session,verify,run,MODEL,SHA,require
from codec import Codec
from distill_inputs import SUR,GIVEN,CITIES,WORDS,IND

# Synthetic combinations, not new evaluation cases. Never use the spans as training targets.
CLAUSES="""本院收到当事人递交的补充说明
关于拖欠工资一事尚有争议
请保留货运单据和报销凭证
依照合同约定的方式交付标的物
原告起诉被告要求返还款项
承租人应在期限届满前搬离
现有聊天记录不足以证明对方知情
该证据仅有复印件且对方不予认可
双方未约定逾期付款利息
在第一次庭审中增加诉讼请求
主张相应的迟延损失
除当庭出示的资料以外
通知书已于昨日投递至指定地点
对办案人员提出的疑问作出解释
登记簿显示为共有财产
货物仍由仓库保管员看管
申请执行人同意分期受偿
上诉请求缺乏事实及法律依据
按照原告提交的书面意见
代理律师对笔迹真实性提出异议
双方均未向法院提供新的证据
该约定不违反法律强制性规定
经营范围包括产品维修及售后服务
对账单未加盖财务专用章
工程量应以验收单记载为准
清算组已于近日向全体债权人发出通知
公证处保存原件备查
如不服本判决可在法定期限内提起上诉
有关税费由买方自行承担
交通运输部门要求尽快消除隐患
送达回证上的签收日期被涂改
再审期间暂缓执行原判
仲裁裁决已发生法律效力
未成年人由其监护人代为签订协议
赔偿范围包括医疗费护理费和误工费
第一条  双方的权利和义务
当事人未在指定期限内补充材料
租赁房屋存在漏水和门窗破损现象
本合同一式两份各执一份
函告如下
借款到期未还
违约方应赔偿实际经济损失
未经书面同意不得转让
保险人拒绝承担赔偿责任
工伤认定决定已经送达
残疾辅助器具费由双方协商
维修发票不能证明事故原因
如有遗漏请及时与我方联系
委托事项及授权范围另附清单
本案现已审理终结
履行地点和付款时间均无争议
被告经传票传唤无正当理由拒不到庭
证人陈述与现场照片相互印证
查封扣押冻结期限自次日起计算
其余请求予以驳回""".splitlines()
PREFIX="""原告 被告 被上诉人 原审第三人 申请再审人 申请执行人 被申请人 委托诉讼代理人 受托人 法定代表人 工人 经办人 负责人 经理 项目负责人 收件人 出借人 证人 司机 当事人 债务人 供货人 收款人 通知 听取 联系 由 交给 向 据 经 另查 其中 附件记载 庭审中 根据 签署人""".split()
SUFFIX="""签字确认 对上述事实无异议 表示拒绝接收 到庭参加诉讼 为本案提供担保 承认收到了款项 提交了银行凭证 未按时办理手续 参加调解 在笔录上签名 仅负责货物装卸 收取了定金 向法庭出示了证件 提出申诉 支付全部费用 出具收据 未提出书面异议 负责结算 说明了原因 认为合同无效 系合同一方 同意解除合同 申请司法鉴定 否认借款事实 已离职 提交辞职申请 拒绝履行 借款一万元 于次日转账 完成了交接 已收悉 发函催收 负责向对方赔偿""".split()
NAME_EXTRA='方竹雪冰木石庭怀音凡燕来青渊浩清童和熙梦彤阳山峰茵水润月荷江飞渡苏芷澜林行瑜亭南星奕琼海宁淼千倩舟晗悠晓绮远言云慧淇颖宁北尧诗华元雨善听易弦清源希树楠之山光成怡柳静夕章雪畅驰南嘉睿淑岭月蓉芮正恒白羽慕钧弋蔚岩平盈旭洲穆竹恬小芊贺凌辰越岑朗翔淳璇秋霁城若雁长宁敏扬溪茗坚庭博益耀彦敏默弘瑜航红远思纯凯庭泽'
PLACES='平江 西桥 城北 东河 新港 清远 宝华 柳林 双江 丰园 云岭 星沙 南湖 华阳 金山 安宁 龙泉 和平 汉阳 松山 和顺 临海 河西 建设 开发 东城 望江 江宁 海港 鼓楼 南关 秀洲 晋安 莲湖 青云'.split()


def generate(n=2048):
    rng=random.Random(37217)
    ch=rng.choice
    def word(bag,*lens):
        return ''.join(rng.choices(bag,k=ch(lens)))
    def name():
        return ch(SUR)+word(GIVEN+NAME_EXTRA,1,2,2,2)
    def org():
        return ch(['',ch(CITIES)+'市',ch(CITIES),''])+word(WORDS+NAME_EXTRA,2,2,3) + ch([
            ch(IND)+ch(['有限公司','股份有限公司','有限责任公司','有限合伙企业']),
            ch('印刷厂 劳务服务部 建筑事务所 工程队 人民医院 物流中心 商行 合作社 学校 建设集团 保险公司 信用社 律师事务所 会计师事务所 物业公司 科技公司 超市 机械厂 研究所 农村商业银行'.split())])
    def addr():
        return (ch(['',ch(CITIES)+'市'])+ch(PLACES)+ch('区 县 镇 街道'.split())+ch(PLACES)+ch('路 街 巷 大道 东路 里'.split())
                +str(rng.randint(1,780))+'号'+ch(['',str(rng.randint(1,9))+'单元','院内',str(rng.randint(110,2100))+'室','三楼','甲座','二层']))
    def clause():
        k=rng.randrange(10)
        if k<4:
            return ch(CLAUSES)
        if k==4:
            return ch('住址 住 户籍地 现居住于 位于 搬至 住所地 经营地址 送达地址 邮寄至 登记地为 施工地点为'.split())+ch(['：','',''])+addr()+ch(['','','的房屋','的仓库'])
        if k==5:
            return name()+ch(['与','及','和','、','诉','向'])+ch([name(),org()])+ch(SUFFIX)
        if k==6:
            return ch(['受雇于','将货物交付给','根据','致','系','任职于','由','就','因'])+org()+ch(['','提供的材料','出具的说明','委托','代为保管','的员工'])
        return ch(PREFIX+['']*6)+ch(['：','','',' ',''])+(name() if k<9 else org())+ch(['','','',ch(SUFFIX)])+ch(['','，',''])+ch(SUFFIX)
    seen=set()
    while len(seen)<n:
        x=ch(['，','。','；','\n']).join(clause() for _ in range(ch([2,3,3,4])))+'。'
        if rng.random()<.20:
            j=rng.randrange(1,len(x))
            x=x[:j]+'\n'+x[j:]
        key=''.join(x.split())
        if key not in seen:
            seen.add(key)
            yield x


def collect(root,dest):
    verify(root)
    dest.mkdir(mode=0o700)
    start=time.perf_counter()
    cpu=time.process_time()
    tok=Codec(root/'vocab.txt')
    s=session(root/MODEL,3)
    xs=list(generate())
    rows=[tok.encode(x) for x in xs]
    ix=sorted(range(len(rows)),key=lambda i:len(rows[i][0]))
    zs=[None]*len(xs)
    for j in range(0,len(rows),16):
        indices=ix[j:j+16]
        for k,z in zip(indices,run(s,[rows[i][0] for i in indices]),strict=True):
            zs[k]=z
    p=dest/'context.npz'
    np.savez(p,ids=np.concatenate([x for x,y in rows]),sizes=[len(x) for x,y in rows],
             offsets=np.concatenate([y for x,y in rows]),scores=np.concatenate(zs))
    save(dest/'measure.json',dict(data={'context':dict(rows=len(rows),tokens=sum(len(z)-2 for z in zs),
        sha256=sha(p))},teacher=SHA,generator=sha(__file__),wall_s=time.perf_counter()-start,
        cpu_s=time.process_time()-cpu,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))


if __name__=='__main__':
    collect(*map(Path,sys.argv[1:]))
