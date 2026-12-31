# 候选数学原件 R19（公开脱敏版）：跨月零 Token 在途案件生命周期守护自动机（含倒排函数决定集次线性唤醒）与 54 项言语行为/非标条款微原语确定性 Mealy 编译定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/地名/例数、零本地路径、零账号状态），未编写 `.lean`、未运行 CI、未做实机硬件测速（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN` / `MEASUREMENT_NOT_RUN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **唯一目的与补缺定位**：针对前文提出的五大主动接替能力中尚未完整落盘为独立数学原件的两块核心地基——**(1) 第 5 项能力“跨月零 Token 在途案件生命周期守护机”（把 `ApplicationV4` 从单次静态问答升级为跨数月跟踪财产保全续封前置窗、管辖异议/鉴定/破产动态时钟打断与新法/新 LPR/新入库案例推入时零大模型参与的毫秒级雷达）**，以及 **(2) 第 2 项能力“人话拉扯与非标合同条款 $\to$ 闭合 `fact_key`”的完整 54 项正交微原语分类代数与确定性 Mealy 有限状态转换机（将 `R18-4` 的 7 原语雏形扩展至覆盖要约/反要约《民法典》第 488 条、沉默不视为承诺第 479 条、质量异议期、附条件汇票给付及调解隔离全场景）**，给出完整定义、构造、充要/充分条件、最小反例与 A 线形式化接口。

---

## 1. 缺口 GAP-R19.1：跨月零 Token 在途案件生命周期守护自动机与倒排函数决定集（`Det`-Index）次线性唤醒定理

### 1.1 现有证据（单次无状态 `ApplicationV4.evaluate` vs 跨月动态在办库断点）

1. **既有内核边界**：
   - `juris-calculus@df3fa396` `compiler_core/application.py` 的 `ApplicationV4.evaluate` 是**单点时间断面纯函数**：给定某一刻的 `request.decision_time`、`source_bundle_ref` 与 `rule_pack_ref`，输出一份静态密封审计包 `EvaluationEnvelopeV4`。
   - `error-maps/cn/01_覆盖账.md` 与 `03_工程控制表.md`（`B3` 程序状态、`B4` 时间期限、`C-ARCH-回查`）揭示真实办案跨越数月至数年，静态单次求值漏掉了三大高危动态失效：
     1. **财产保全续封提前窗断档与首封顺位坠落**：银行账户冻结（最长 1 年）、动产查封（2 年）、不动产/其他财产权查封（3 年）不仅有届满日 $T_{\mathrm{exp}}$，更有法定/实务提前申请续封安全窗口 $[T_{\mathrm{exp}} - \Delta_{\mathrm{lead}},\ T_{\mathrm{exp}} - \Delta_{\mathrm{guard}}]$（如提前 $15\sim 30$ 日递交续封申请）；一旦错过窗口，**首封处置权瞬间坠落为轮候后顺位甚至彻底脱封转移财产**！
     2. **程序事件对在途时钟的非单调中断/挂起/换轨**：在审期间突发“对方在答辩期内提管辖权异议”、“法院准许启动司法鉴定扣除审限/举证期”、“债务人被裁定受理破产触发 `C-B3-破产止付` 全案中止并切换债权申报时钟”，原有固定上诉/答辩/履行倒计时瞬间失效并切换至新状态轨！
     3. **在办期间外部环境快照更新（零 Token 增量唤醒刚需）**：若律所/机构在办库有 $N_{\mathrm{case}} = 10,000$ 件在途案件，每当新月度 LPR 公布、次年国办调休节假日表发布或新版签名规则包（含新入库最高院穿透口径 `R18-5`）推入时，若用大模型逐案重读卷宗，每次更新需烧掉数千万 Token；若不重扫，在途案件将继续沿用旧顺延表或旧口径导致失权！

### 1.2 候选数学：双索引纵向案件守护自动机（`LongitudinalWatchdog`）与零 Token 次线性精确唤醒定理

#### 形式化构造：在办案件密封状态元组与“最小堆时间雷达 + 倒排决定集索引”双引擎
对在办库 $\mathfrak{R} = \{1, \dots, N_{\mathrm{case}}\}$ 中的每一件案件 $m \in \mathfrak{R}$，在首次或上次求值完结时，除保存密封包 $B_m$ 外，仅驻留以下紧凑确定性元数据四元组：
$$\Sigma_m := \bigl(\mathrm{final}_m,\ S_{\mathrm{det}}(m),\ \mathcal{C}_{\mathrm{clocks}}(m),\ \sigma_{\mathrm{proc}}(m)\bigr),$$
其中：
1. $\mathrm{final}_m \in \{0, 1\}$ 为已生效终审且执行终结归档标志（区别于“终结本次执行程序 `终本`”：`终本` 案件 $\mathrm{final}_m = 0$，仍挂载财产线索与恢复执行监控！）；
2. $S_{\mathrm{det}}(m) \subseteq \mathcal{U}_{\mathrm{fact}} \sqcup \mathcal{U}_{\mathrm{ext}} \sqcup \mathcal{U}_{\mathrm{rule\_fam}}$ 为该案当前所有活跃与待决分支的**函数决定集**（由 `R17-2` 定义，包含该案引用的外部日历年份键 `cal_year`、LPR 期次键 `lpr_epoch`、母法规范族键 `mother_fam_id` 及各主体存续状态键 `entity_status(id)`）；
3. $\mathcal{C}_{\mathrm{clocks}}(m) = \{c_{m,1}, \dots, c_{m,k_m}\}$ 为该案当前全部**活跃法定/保全时钟集合**，每个时钟 $c = (\mathrm{kind}, t_{\mathrm{warn}}, t_{\mathrm{crit}}, t_{\mathrm{exp}}, \mathrm{suspend\_flag})$ 显式携带预警触发点 $t_{\mathrm{warn}} = T_{\mathrm{exp}} - \Delta_{\mathrm{lead}}$、紧急红线点 $t_{\mathrm{crit}} = T_{\mathrm{exp}} - \Delta_{\mathrm{guard}}$ 与法定届满点 $t_{\mathrm{exp}} = T_{\mathrm{exp}}$。

在全局维护两个**纯确定性内存/键值索引结构（零神经网络权重）**：
- **索引 I（全局时钟最小堆 $\mathcal{H}_{\mathrm{time}}$）**：按每个非挂起时钟的下一最近阈值点 $\tau_{\mathrm{next}}(c) \in \{t_{\mathrm{warn}}, t_{\mathrm{crit}}, t_{\mathrm{exp}}\}$ 建二叉最小堆；每日历滴答 $t_{\mathrm{now}}$ 仅弹出所有满足 $\tau_{\mathrm{next}}(c) \le t_{\mathrm{now}}$ 的到期事件！
- **索引 II（外部环境与主体状态倒排决定表 $\mathcal{I}_{\mathrm{inv}}$）**：对每个环境/外部依赖键 $u \in \mathcal{U}_{\mathrm{ext}} \sqcup \mathcal{U}_{\mathrm{rule\_fam}} \sqcup \mathcal{U}_{\mathrm{entity}}$，维护依赖该键的未结案件倒排桶：
  $$\mathcal{I}_{\mathrm{inv}}(u) := \bigl\{m \in \mathfrak{R} \;\big|\; \mathrm{final}_m = 0 \;\land\; u \in S_{\mathrm{det}}(m)\bigr\}.$$
  *特殊穿透绑定*：由定理 `R18-5`，每条母法族 `mother_fam_id` 的倒排桶自动登记所有行为时适用该母法的未终审案件——因此一旦推入依附该母法的新版最高院穿透规则或侧车预警，直接沿 `mother_fam_id` 精确命中受影响未结旧案！

定义外部变更批次 $\Delta\Omega_t$（含日历推进 $t_{\mathrm{now}}$、新外部快照变更键集 $\Delta U_{\mathrm{ext}}$、某案新收程序回执事件 $e_{m_0}$）下的**零 Token 守护调度步** $\mathsf{WatchdogStep}(\mathfrak{R}, \Delta\Omega_t)$：
1. **定时滴答唤醒**：从 $\mathcal{H}_{\mathrm{time}}$ 连续弹出全部 $\tau_{\mathrm{next}}(c) \le t_{\mathrm{now}}$ 的时钟条目（共 $K_{\mathrm{due}}$ 条），直接生成续封/上诉/举证预警单并将 $\tau_{\mathrm{next}}$ 推至下一阶阈值；
2. **程序状态迁移重挂时钟**：若单案 $m_0$ 收到结构化程序回执 $e_{m_0}$（如 `管辖异议已受理`、`破产申请已裁定受理`、`续封裁定已送达协助执行回执`；注意仅收执 `ReceiptIssued` 绝不消除原续封倒计时，必须见到正式生效协助执行回执 `Effective` 才重置下一周期 $T'_{\mathrm{exp}}$！），按确定性程序转移表冻结/销毁旧时钟并压入新时钟；
3. **环境快照增量重算**：收集受影响在办案子集 $\mathcal{M}_{\mathrm{hit}}(\Delta U_{\mathrm{ext}}) := \bigcup_{u \in \Delta U_{\mathrm{ext}}} \mathcal{I}_{\mathrm{inv}}(u)$，**仅对 $m \in \mathcal{M}_{\mathrm{hit}}$** 在其已持久化的闭合事实快照上调用零 Token 的 `ApplicationV4` / `R17-2` 内核重核（完全不重跑前端文档抽取模型！）。

---

#### 定理 R19-1（在途守护机的零大模型 Token 开销、零漏报续封/新口径及次线性复杂度定理）

**定理陈述**：
设在办库规模为 $N_{\mathrm{case}}$，每案平均活跃时钟数 $\le \bar{k} = O(1)$、决定集大小 $|S_{\mathrm{det}}(m)| \le s_{\max} = O(1)$。在任意日历推进与外部环境快照更新 $\Delta U_{\mathrm{ext}}$ 下（假设各案已有已准入结构化事实快照无需重新 OCR/抽取新纸质文档）：
1. **（严格零大模型/小模型 Token 消耗）** 滴答唤醒、程序时钟切换与已准入事实上的环境快照重算全过程调用神经网络前向次数**恒等于 $0$**（$\mathrm{Tokens}_{\mathrm{watchdog}} \equiv 0$）。
2. **（完备无漏与既判力零误扰等价性）** 若对每件未结案 $m$（$\mathrm{final}_m = 0$），$S_{\mathrm{det}}(m)$ 满足 `R17-2` 函数决定性谓词 $\mathsf{Det}(\mathcal{F}_m, S_{\mathrm{det}}(m))$（且母法族键已纳入 $S_{\mathrm{det}}(m)$），则对一切不在唤醒集 $\mathcal{M}_{\mathrm{hit}}(\Delta U_{\mathrm{ext}})$ 中的未结案件 $m' \notin \mathcal{M}_{\mathrm{hit}}$，其在新环境下的内核求值结果与到期日均与旧快照**逐位恒等**（漏唤醒率 $= 0\%$）；对一切 $\mathrm{final}_m = 1$ 的终审结案案件，因不入 $\mathcal{I}_{\mathrm{inv}}$，新入库口径误触发翻案率 $= 0\%$；对续封仅停在 `ReceiptIssued` 未达 `Effective` 的案件，原 `t_crit / t_exp` 红线闹钟被提前误撤的概率 $= 0\%$。
3. **（次线性时间复杂度）** 单步守护处理耗时精确受控于实际到期与受影响子集大小：
   $$T_{\mathrm{watchdog}}(\Delta\Omega_t) = O\Bigl(K_{\mathrm{due}} \log N_{\mathrm{case}} \;+\; \sum_{u \in \Delta U_{\mathrm{ext}}} |\mathcal{I}_{\mathrm{inv}}(u)| \cdot C_{\mathrm{JC\text{-}eval}}\Bigr),$$
   当单次专项法规/某期 LPR/某企业破产公告仅命中稀疏子集 $|\mathcal{M}_{\mathrm{hit}}| \ll N_{\mathrm{case}}$ 时，相对全库重扫 $O(N_{\mathrm{case}})$ 实现数量级降阶。

**证明**：  
(1) 索引 I（二叉堆比较）与索引 II（哈希倒排表查找 + 纯符号 `ApplicationV4.evaluate`）不含任何语言模型算子。  
(2) 若 $\mathrm{final}_{m'} = 0$ 且 $m' \notin \mathcal{M}_{\mathrm{hit}}(\Delta U_{\mathrm{ext}})$，则 $\forall u \in \Delta U_{\mathrm{ext}},\ u \notin S_{\mathrm{det}}(m')$，即新旧环境状态在 $S_{\mathrm{det}}(m')$ 上的投影完全相等 $w_{\mathrm{new}}|_{S_{\mathrm{det}}(m')} = w_{\mathrm{old}}|_{S_{\mathrm{det}}(m')}$；由 `R17-2` 函数决定性定义立得 $\mathcal{F}_{m'}(w_{\mathrm{new}}) = \mathcal{F}_{m'}(w_{\mathrm{old}})$。回执门禁直接继承 `R11-1`（$\mathsf{ReceiptIssued} = 2 < 5 = \mathsf{Effective}$），未达 $5$ 时旧时钟不出堆。  
(3) 二叉堆弹出 $K_{\mathrm{due}}$ 次并推入下一阶段阈值的摊还比较次数为 $O(K_{\mathrm{due}} \log(N_{\mathrm{case}}\bar{k})) = O(K_{\mathrm{due}} \log N_{\mathrm{case}})$；哈希桶遍历耗时正比于 $\sum_{u \in \Delta U_{\mathrm{ext}}} |\mathcal{I}_{\mathrm{inv}}(u)|$。 $\blacksquare$

### 1.3 最小独立反例（R19-C1：提交续封申请拿到电子收执即撤除闹钟导致首封脱封 vs 守护机双态锁死）

- **合成反例设置**：某首封银行账户冻结将于第 $365$ 日届满（`t_warn = 335`, `t_crit = 350`, `t_exp = 365`）。承办人于第 $340$ 日在线提交续封申请书，电子法院返回 `{status: "ReceiptIssued"}`，但执行法官因材料缺漏于第 $348$ 日内网退回补正，未向银行送达协助续冻通知书（未达 `Effective`）。
  - **朴素日历待办软件翻车**：承办人或小模型在第 $340$ 日见“已提交续封”即勾选完成消除提醒，第 $365$ 日零时银行冻结自动失效，被轮候查封人顶替首封顺位，造成全案执行不能；
  - **定理 `R19-1` 守护自动机**：因回执状态 $2 < 5$（未见协助执行送达生效凭证），第 $350$ 日 `t_crit` 紧急红线闹钟照常拉响，强制拦截脱封事故！

---

## 2. 缺口 GAP-R19.2：完整 54 项言语行为与非标条款微原语正交基（$\Sigma_{\mathrm{SA},54}$）及确定性 Mealy 编译状态机

### 2.1 现有证据与从 7 原语扩至 54 原语完备基的必要性
`R18-4` 仅对“债务重述+模糊催款”给出了 7 原语子集；但真实民商事合同非标条款与多轮微信/函件交涉还频繁涉及：**实质性变更承诺构成反要约（《民法典》第 488 条）、单纯沉默不构成承诺（第 479 条，除非有交易习惯或先前约定）、附异议/无异议签收与质量检验期除斥、商业承兑汇票/背书附条件给付、同时履行/不安抗辩权催告与担保请求、债务加入 vs 免责式债务转移（需债权人明示同意第 551 条）**。若不把这层语用原子一次性封死为正交有限字母表，小模型仍会在未覆盖话术上自由猜结论。

### 2.2 候选数学：六族 54 项纯客观微原语划分与确定性 Mealy 转换器 $\mathcal{T}_{54}$

将前端小模型的全部非结构化交涉/非标条款抽取输出严格锁死在 **6 个正交族、共 54 个纯客观言语行为微原语** $\Sigma_{\mathrm{SA},54} = \bigsqcup_{g=1}^6 \Sigma_g$（小模型**只标客观话语行为与字面参数，绝不输出任何法律效力判断**）：

1. **族 I：基础债项与履行事实陈述族（9 项）**：`SA01_AckPrincipalExact`（提及确定欠款额）、`SA02_AckDebtExistenceUnliquidated`（承认欠款但数额待对账）、`SA03_DisputePrincipalAmount`（否认或异议本金额）、`SA04_DeliverGoodsOrWork`（声明已交货/完工）、`SA05_SignReceiptClean`（无异议签收单据）、`SA06_SignReceiptWithDefectNote`（签收但注明数量/外观瑕疵）、`SA07_IssueInvoice`（已开具约定税票）、`SA08_WithholdInvoiceNotice`（声明未开票/暂缓开票）、`SA09_TransferCommercialDraft`（交付/背书商业汇票而非现汇）。
2. **族 II：要约、变更提议与附条件让步族（10 项）**：`SA10_InitOffer`（初始缔约要约）、`SA11_ProposeExtendDeadline`（单方请求宽限期）、`SA12_ProposeInstallmentPlan`（提议分期还款计划）、`SA13_ProposeReducePrincipalOrPenalty`（提议减免本金/违约金/利息）、`SA14_CondSettlementOffer`（附生效条件的一揽子和解提议：“若 X 日前付清 A 则免 B”）、`SA15_ProposeSubstitutePerformance`（提议以物抵债/替代给付）、`SA16_ThirdPartyJoinDebtStmt`（第三人表示愿共同偿还）、`SA17_ThirdPartyAssumeReplaceRequest`（提议由第三人替代原债务人并免除原债务人）、`SA18_ProposeChangeForumOrArb`（提议变更管辖或转仲裁）、`SA19_RevokeOrWithdrawOffer`（撤回/撤销未承诺提议）。
3. **族 III：承诺、反要约、模糊回应与沉默族（9 项）**：`SA20_ExplicitUncondAccept`（与提议条款逐项一致的无条件明示同意）、`SA21_AcceptWithMaterialChange`（表示同意但修改金额/期限/违约责任/管辖等实质条款 $\to$ 第 488 条反要约！）、`SA22_AcceptWithMinorNonMaterial`（非实质性附言且要约人未及时反对）、`SA23_AmbiguousUrgePartialPay`（模糊催付如“先打 5 万再说”，未明示同意减免条件）、`SA24_ReadNoReplySilence`（已读未回/单纯沉默）、`SA25_PriorSilentDeemedAcceptClause`（存在先前书面约定“收到对账单 N 日内不提异议视为确认”）、`SA26_ExplicitReject`（明示拒绝提议）、`SA27_AckReceiptPendingBossApproval`（表示收悉但声明须报上级/董事会审批，无当场代表权）、`SA28_ConditionFulfilledPayment`（在附条件和解限定期限内足额完成约定给付）。
4. **族 IV：催告、抗辩行使、异议与权利保留族（10 项）**：`SA29_FormalDemandPay`（催告履行债务）、`SA30_DemandWithReasonableCureWindow`（催告并指定合理宽限期 $\to$ 第 563 条法定解除前置）、`SA31_NoticeTermination`（发出解除合同通知）、`SA32_ObjectTerminationWithinWindow`（在异议期内对解除通知提异议）、`SA33_RaiseQualityObjectionTimely`（在检验期/质量保证期内提具体质量异议）、`SA34_RaiseQualityObjectionLate`（超检验期后首次提质量瑕疵）、`SA35_InvokeSimultaneousDefense`（主张对方未履约/未开票主给付义务而拒付）、`SA36_InvokeInsecuritySuspend`（主张对方经营恶化/转移财产中止履行并要求提供担保）、`SA37_ProvideAdequateSecurity`（提供足额履约担保）、`SA38_ExplicitReservationOfRights`（明示保留追索违约金/利息/余款权利）。
5. **族 V：清偿指定、抵销与非标计费条款族（8 项）**：`SA39_DebtorDesignateDebt`（给付时债务人明示指定清偿哪笔主债 $\to$ 第 560 条）、`SA40_OffsetNoticeMutualDue`（发出法定抵销通知）、`SA41_ClauseDisguisedOccupationFee`（合同非标写“资金占用费/管理服务费/滞纳金”实为逾期违约/利息需过上限门）、`SA42_ClausePreDeductedFee`（合同约定放款时预先扣除服务费/首期息 $\to$ 砍头息重设本金门）、`SA43_ClauseCompoundRollover`（约定前期欠息滚入后期本金计复利 $\to$ 首期本金 $4\times\mathrm{LPR}$ 总封顶门）、`SA44_ClauseDepositOrEarnestLiteral`（字面写“订金/保证金/诚意金”无定金罚则明文 vs 写明“定金”）、`SA45_ClausePenaltyPlusLoss`（同时约定违约金与损失赔偿计算办法）、`SA46_ClausePayWhenPaid`（背靠背“收到业主款后再付分包”条款效力审查门）。
6. **族 VI：语境隔离与主体权限信封族（8 项）**：`SA47_CourtOrArbMediationEnv`（法院/仲裁庭主持调解笔录语境 $\to$ 激活第 107 条自认屏蔽）、`SA48_PrivateSettlementWithoutPrejudice`（私下和解声明“不作为诉讼自认/不损权利”）、`SA49_SpeakerHasSpecialPOA`（发言人持有代为变更/放弃/和解特别授权）、`SA50_SpeakerOrdinaryEmployeeNoAuth`（普通业务员/财务对账员无处分变更权）、`SA51_CompanyOfficialSealAffixed`（加盖备案公章/合同专用章）、`SA52_PrincipalSubsequentRatification`（本人事后书面追认或直接按新条款接受履行）、`SA53_ElectronicDeliveryAgreed`（当事人已书面确认电子送达地址且不含禁止类文书）、`SA54_CoerceOrFraudContestFlag`（存在胁迫/欺诈撤销抗辩争议标记）。

---

#### 定理 R19-2（54 原语确定性 Mealy 转换器的四大民法典硬状态不变量与小模型假设空间指数降维定理）

定义在时间排序且绑定发言方与权限标签的事件流 $\bigl((t_1, p_1, a_1), \dots, (t_T, p_T, a_T)\bigr) \in (\mathbb{Z} \times \mathcal{P} \times \Sigma_{\mathrm{SA},54})^T$ 上运行的确定性有限状态 Mealy 转换器 $\mathcal{T}_{54}$。则 $\mathcal{T}_{54}$ 在 $O(T)$ 确定性转移步内编译产出 `ApplicationV4` 闭合事实与分支请求，且严格保证以下四条大语言模型高频翻车的中国民商法状态不变量：
1. **（第 488 条反要约不变量）** 序列 `(SA13_ProposeReduce, SA21_AcceptWithMaterialChange)` **恒转移至“新反要约挂起未承诺态”**（绝不置 `contract.modified = True`，除非原提议方随后对反要约发出 `SA20_ExplicitUncondAccept`！）；
2. **（第 479 条单纯沉默非承诺不变量）** 序列 `(SA11/12/13, SA24_ReadNoReplySilence)` 在无 `SA25_PriorSilentDeemedAcceptClause` 先前有效约定（且无法定/交易习惯显式准入凭证）时，**恒保持原合同未变更态**（误判默示同意率 $= 0\%$）；
3. **（第 551/552 条债务转移 vs 债务加入严格分流不变量）** 第三人发出 `SA16_ThirdPartyJoinDebtStmt` 转移至连带/并存债务加入（原债务人不免责，`R14-1` 第一顺位扩容）；而 `SA17_ThirdPartyAssumeReplaceRequest` 在缺少债权人 `SA20_ExplicitUncondAccept`（如债权人仅保持 `SA24` 沉默或 `SA23` 模糊收款）时，**原债务人免责状态恒为 `False`**（依《民法典》第 551 条：债权人未明示同意债务转移的，不发生免责转移，至多按存疑双轨提示债务加入对照分支！）；
4. **（小模型端到端多轮耦合错误率降维）** 相比让小模型跨 $T$ 轮对话直接预测 $K$ 个耦合法律要件命题的联合布尔向量（输出空间 $2^K$，且第 $T$ 轮状态强依赖第 $1\dots T-1$ 轮长程交互），分层架构“单句窗口 54 分类 + 确定性 $\mathcal{T}_{54}$ 状态折叠”将小模型每步任务固定为上下文宽度 $O(1)$ 的闭合 54 分类：只要单步原语分类错误率 $\le \varepsilon_{\mathrm{sa}}$，整段 $T$ 轮编译失误率显式受联合界 $T \cdot \varepsilon_{\mathrm{sa}}$ 控制，且对一切满足单步正确分类的任意长复杂交涉序列（包括“提议 $\to$ 反要约改数字 $\to$ 已读不回 $\to$ 部分打款未达附条件免除门槛”四连环陷阱），法律状态推导错误率**恒等于 $0$**！

**证明**：  
(1)–(3) 直接由有限状态机 $\mathcal{T}_{54}$ 的状态转移表编码给出：状态寄存器 `PendingProposal` 在读入 `SA21` 时覆写提议发起方为对方并重置 `Accepted := False`；读入 `SA24` 时仅当 `HasPriorDeemedClause == True && ElapsedDays >= N_clause` 才置对账确认，否则空转移；`OriginalDebtorReleased` 转移边唯一受控于守卫条件 `CreditorAction == SA20 &&CreditorAuth == Valid`。  
(4) 因 $\mathcal{T}_{54}$ 为确定性纯函数，当 $\forall \tau \in \{1,\dots,T\},\ \hat{a}_\tau = a^\star_\tau$ 时，$\mathcal{T}_{54}(\hat{a}_{1:T}) \equiv \mathcal{T}_{54}(a^\star_{1:T})$；由布尔联合界 $\Pr[\exists \tau \le T : \hat{a}_\tau \ne a^\star_\tau] \le \sum_{\tau=1}^T \Pr[\hat{a}_\tau \ne a^\star_\tau] \le T \varepsilon_{\mathrm{sa}}$。 $\blacksquare$

### 2.3 最小独立反例（R19-C2：附条件和解“月底前付清 80 免 20，逾期恢复原额 100”而债务人月底只付了 50！）

- **合成反例设置**：原核定欠款 $100$ 单位。债权人发 `SA14_CondSettlementOffer`（“若第 30 日前一次性付足 $80$，余款 $20$ 免除；否则按原债 $100$ 计”），债务人回 `SA20_ExplicitUncondAccept`，但截至第 $30$ 日仅转款 $50$（未触发 `SA28_ConditionFulfilledPayment`，触发条件未成就！）。
  - **大模型常见翻车**：看到双方曾达成“$80$ 结清”合意，直接按 $80 - 50 = \mathbf{30}$ 判令剩余欠款！
  - **$\mathcal{T}_{54}$ 确定性转移**：因第 30 日截止滴答到来时累计实付 $50 < 80$（`SA28` 未成就），附生效条件的免除条款自动失效回退原债 $100$，已付 $50$ 转入 `R12-2` 常规冲抵，精确输出剩余本金 $\mathbf{50}$！

### 2.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R19.1~2）**：
  1. 在途守护机：在 $10,000$ 件模拟在途案库上注入单期 LPR 更新、单条母法新入库口径与 50 件续封仅收执未生效陷阱，大模型调用 Token 数 $= 0$，受影响案件召回率 $= 100\%$，终审既判力案件误唤醒率 $= 0\%$；
  2. 54 原语转换器：在包含“反要约改价（488 条）”、“已读不回（479 条）”、“免责债务转移债权人未明示同意（551 条）”、“附期限减免逾期未付足回退原债”四类多轮交涉基准上，给定正确微原语序列时状态机法律推导准确率 $= 100\%$。
- **对接 JC 与 A 线接口**：`LongitudinalWatchdog` 直接复用 `AuditBundleStoreV4` 密封包与 `R17-2` `Det` 集合；$\mathcal{T}_{54}$ 输出直接映射为 `FactCandidateV4` 与 `BranchResultV4`；A 线可在 `WatchdogAndSpeechActMealy21.lean` 中对 54 字母表有限自动机的四条不变量做归纳机证。
