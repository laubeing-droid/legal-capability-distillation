"""Synthetic queries. No gold or evaluation input."""
import random,resource,sys,time
from pathlib import Path
import numpy as np
from teacher import verify,session,run,MODEL,sha,save,require
from codec import Codec

SUR='赵钱孙李周吴郑王冯陈褚卫蒋沈韩杨朱秦尤许何吕施张孔曹严华金魏陶姜戚谢邹柏水窦章云苏潘葛奚范彭郎鲁韦昌马苗方俞任袁柳鲍史唐费廉岑薛雷贺倪汤殷罗毕郝安常乐于时皮卞齐康伍余顾孟平黄萧穆尹姚邵汪毛禹米贝明成戴宋茅庞熊纪舒项祝董梁杜阮蓝闵席季麻贾路江童颜郭梅盛林徐邱骆高夏蔡田樊胡凌霍虞万卢柯管莫房应丁宣邓单杭洪包左崔吉龚程陆翁裴向卓叶阎廖曾谭汪付龙万段牛白石廖范傅黎邢邵邱程邓陆钟朱'
GIVEN='梓沐熙泽妍瑾文宇念澄岩佳岚铭钰安然竹清海彤丽萍建军国明华晓强志伟小光慧玲飞峰燕艳云刚斌敏磊欣静洋军梅勇红亮平春东林娟超杰江康胜永德俊松芳健菲娜双正阳忠浩霞媛荣亚丹远天金山强洲瑞龙兴顺和景星之书君宸悦涵一博瑶辰希嘉义剑聪风扬秋波坤彬毅宏舒玉雨心宁凯英芬爱良涛秀晖晓萌旭新鹏成涛辉月军敏涵兰达惠青琴勤凡雪泽畅莎涵志灿莹倩冬建忠义力虎强学诚中庆倩辉泽航昊昂琪哲瑶长凤江海静雨昂维益宁庆丰童思言礼仪利强波红蓉清家南清文浩树朋民才柳青琳志纯川洁阳强英丽宏洁'
CITIES='南京 济南 珠海 厦门 海口 大同 赣州 桂林 大连 宁波 徐州 武汉 福州 长沙 青岛 上海 广州 深圳 中山 重庆 合肥 银川 武威 西宁 太原 成都 杭州 石家庄 南宁 兰州 南昌 西安 郑州 天津 北京 苏州 常州 嘉兴 无锡 昆明 南通 温州 沈阳 唐山 贵阳 淮安 东莞'.split()
IND='电子 技术 科技 机电工程 建筑工程 航运 金属材料 智能装备 酒店管理 软件开发 汽车服务 化工 医疗器械 商业保理 贸易 商贸 物流运输 物业管理 环保 信息咨询 食品 饮品 家居装饰 实业 设备租赁 网络科技 控股 投资管理 保险经纪 服装纺织'.split()
WORDS='海丰城鑫泰恒文顺华金鼎康荣宝东光瑞冠德新科技汇利达源立远景桥港诚伟博锐宏科驰兴盛运明航青天地安昌合建丰本嘉中信维思智慧创聚湾川扬祥优山江湖电云帆弘万龙启卓智雅广通悦峰谷辰联诺正林腾高泽众扬星胜南航格云飞力柏锋兴昌海长清风蓝万耀实鼎雅安辉达明裕福顺诚泰凯德恒智阳湖吴乾水'
PATTERNS=(
'原告{p}诉被告{q}民间借贷纠纷一案，本院依法受理。','委托诉讼代理人：{p}，{o}律师。','申请人{p}经常居住地为{a}，现由{q}出庭。','被告：{o}，住所地：{a}。法定代表人：{p}，总经理。',
'上诉人{p}请求撤销原判，改判由{o}承担费用。','原审查明，{p}在{o}任职期间多次向{q}发函。','证人{q}在笔录上签名，另有{p}经手的收据。','庭审中，{p}提交了{o}的付款凭证。{q}不认可该证据。',
'{p}，男，汉族，户籍所在地{a}，公民身份号码已略。','第三人：{p}，女，现住{a}。','经查，位于{a}的房屋原登记在{p}名下。','货物存放于{a}，收货人{q}已经核对完毕。','房产坐落于{a}。','履行地点：{a}，联系人：{p}。','送达回证上记载的收件地址为{a}，签收人系{p}。',
'申请执行人{o}要求被执行人{p}立即履行生效判决。','{o}与{b}买卖合同纠纷民事二审判决书','甲方：{p}。乙方：{q}。丙方（担保人）：{o}。','{o}授权{p}代为办理，期限至本案审结时止。','{p}确认收到{q}支付的款项人民币{n}元。','收款人：{p}　开户银行：{b}　摘要：合同尾款。','{p}于2024年5月3日入职{o}，岗位为技术员。','审判长 {p}，审判员 {q}，书记员 {r}。',
'现通知{p}于收到本函之日起十日内向{o}退还保证金。','致{o}：贵司与{b}签订的合同已到期，请与{p}联系。','敬请将发票寄至{a}，由{p}签收。','{p}与{q}系亲属关系。{p}同时为{o}股东。','{p}、{q}、{r}代表{o}和{b}参加调解。','{o}（以下简称甲方）的法定代表人为{p}。','被上诉人{b}辩称，{p}离职时已交接完毕。',
'承包单位{o}将工程转包给{p}，{q}负责验收。','据{p}陈述，当日在{a}与{q}商谈了借款事宜。','买方：{o}，卖方：{b}，交付地点：{a}。','{p}签字后将原件交由{q}保管。','{o}的股东名册载明{p}出资{n}万元。','{p}向本院提出请求：判令{q}返还财产。',
'根据当事人提交的证据，本院对上述事实予以确认。','双方协商一致解除合同，未结算款项应当另行支付。','依照中华人民共和国民法典有关规定，判决如下。','债务人未按期履行金钱给付义务，应加倍支付迟延履行期间的债务利息。',
'本案受理费人民币{n}元，由双方各负担一半。','本协议自双方签字盖章之日起生效，一式两份，具有同等法律效力。')
DEV=('借条背面的落款为{q}，收条首页留有{p}的手印。','经办人员{p}确认{b}按时发货，{q}对此没有异议。','搬迁公告所列新址是{a}，此前登记的地址仍未变更。','评估报告由{o}盖章，并由{q}在骑缝处签名。','通知{p}与{q}前来领取文书。','损失数额应以查明的事实为基础核定。','原出租人{p}将{a}交还{b}。','答辩单位{o}未提交劳动合同原件。')


def generate(seed,n,patterns):
    rng=random.Random(seed)
    pick=rng.choice
    def word(bag,*lens):
        return ''.join(rng.choices(bag,k=pick(lens)))
    def person():
        return pick(SUR)+word(GIVEN,1,2,2,2)
    def org():
        city=pick(CITIES)
        start=pick(['',city,city,city+'市'])+word(WORDS,2,2,3,4)
        if rng.random()<.23:
            return start+pick(['律师事务所','信用合作社','医院','工程队','研究院','商业银行股份有限公司','建筑材料经营部','服务中心'])
        return start+pick(IND)+pick(['有限公司','有限公司','有限责任公司','股份有限公司','集团有限公司','有限公司'+city+'分公司'])
    def addr():
        return (pick(CITIES)+'市'+pick('安和区 华城区 鼓楼区 平湖区 锦江区 海淀区 滨江区 白云区 高新区 浦东新区 西湖区 新华区 青山区 朝阳区 江北区'.split())+
                word(WORDS,2,2,3)+pick(['路','大街','南路','街','巷'])+
                str(rng.randrange(1,890))+'号'+pick(['','',str(rng.randrange(1,20))+'栋'+str(rng.randrange(101,2100))+'室']))
    seen=set()
    while len(seen)<n:
        def make():
            return pick(patterns).format(p=person(),q=person(),r=person(),o=org(),b=org(),a=addr(),n=rng.randrange(20,98000))
        x=make()
        if rng.random()<.30:
            x+=make()
        if rng.random()<.15:
            j=rng.randrange(1,len(x))
            x=x[:j]+'\n'+x[j:]
        if ''.join(x.split()) not in seen:
            seen.add(''.join(x.split()))
            yield x


def collect(d,out):
    verify(d)
    out.mkdir(mode=0o700)
    t0=time.perf_counter()
    cpu=time.process_time()
    tok=Codec(d/'vocab.txt')
    s=session(d/MODEL,3)
    stats={}
    for name,n,seed,bank in [('dev',192,9084,DEV),('silver',4096,20261230,PATTERNS)]:
        items=list(generate(seed,n,bank))
        rows=[tok.encode(x) for x in items]
        order=sorted(range(n),key=lambda i:len(rows[i][0]))
        result=[None]*n
        for k in range(0,n,16):
            indices=order[k:k+16]
            z=run(s,[rows[i][0] for i in indices])
            for i,y in zip(indices,z,strict=True):
                result[i]=y
            if k%512==0:
                print(name,k,round(time.perf_counter()-t0,3),flush=True)
        path=out/(name+'.npz')
        np.savez(path,ids=np.concatenate([r[0] for r in rows]),offsets=np.concatenate([r[1] for r in rows]),
                 sizes=np.array([len(r[0]) for r in rows]),scores=np.concatenate(result))
        stats[name]=dict(rows=n,tokens=sum(len(y)-2 for y in result),queries=len(bank),
                         sha256=sha(path),wall_cumulative=time.perf_counter()-t0)
    require(not set(generate(9084,192,DEV)).intersection(items),'family overlap')
    save(out/'measure.json',dict(data=stats,cpu=time.process_time()-cpu,
         rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,teacher=sha(d/MODEL),
         generator=sha(__file__),codec=sha(Path(__file__).with_name('codec.py'))))


if __name__=='__main__':
    collect(*map(Path,sys.argv[1:]))
