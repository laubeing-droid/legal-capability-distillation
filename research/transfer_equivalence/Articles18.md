# 同等业务计算成本的二十篇方法对照

**判据的对象。** 两个方案接收同一份授权材料，在同一业务状态和可观测历史下接受同一套合法性、证据、失败与终态检查。每项改动先说明它保持了哪些观察和合法延续，再核对它省去的工作是否被构建、验证、物化、回退或审查抵消。对于查得同一条号但父证据已经失效的请求，两边都须重取有效凭证。跳过这一步得出的速度优势不具备比较资格。

**原件核对。** 两轮共九篇与十二篇，交集仅第 01 项。本轮对照冻结版本重算本地留存的 17 份 PDF 和 3 份 HTML 摘要，20 件均与原登记的 SHA-256 相符。第 01、05、06 项为 HTML，其余按 PDF。第 02 项另有出版社对照页。版本、摘要及许可证取证分见[剪枝](../transfer_sparse/Prune.md)、[共享证明](../transfer_sparse/METHOD.md)、[差分](../transfer_sparse/Pairwise.md)、[容量](../transfer_sparse/Capacity16.md)及[十二篇逐件记录](../transfer_contract/Articles17.md)所引分文。保留原出版物及本仓数学声明的区别，没有引入论文代码、论文实验数据或由论文推定模型授权。

下表中的 Lean 名称指前轮[证明目录](../transfer_contract/INDEX.md)中可回查的本仓声明。它们检验右列要用的**局部条件**。写明“对照”时，原文结论不作为本仓的证明前提。

## 1　架构、局部误差与删减

|编号和原文位置|移用的条件与已有证明|对同等任务开销的限制|
|---|---|---|
|01 [Formal Mechanistic Interpretability 2602.16823v1](https://arxiv.org/html/2602.16823v1#S4)，§3–4 命题 4–6、附录 B.4–B.6|固定切口，原输入与补丁在联合域上检查，要求拼接闭合。[Prune.monotone、minimal](../transfer_sparse/Prune.lean)仅得包含极小。`wrongProduct` 排除把不同原输入的输出交叉相配。|极小解可能比另一个解多留节点。显式拼接表的行数可能指数增长，`editFloor` 约束此表，不能把它当常量。|
|02 [Shared Certificates 2109.00542v4](https://arxiv.org/pdf/2109.00542v4)，[CAV §3–4](https://link.springer.com/chapter/10.1007/978-3-031-13185-1_7) 算法 1、定理 1|前缀的可靠像被已证集合包含才可复用后缀。[Window.covers、transport](../transfer_sparse/Window.lean)以实际前端相等作充分条件，另需事件覆盖和[入口有效性](../transfer_sparse/Attach.lean)。|构造、包含检查及每包身份检查分别收费。失配须重新取证或保留判断。数值证书不合并权限、历史、父证据。|
|03 [NeuroDiff 2009.09943v1](https://arxiv.org/pdf/2009.09943v1#page=6)，式 1–2、§4.3–4.4|保留同一输入两路对应量的有符号差。[Pairwise.propagate、bounded、cancellation](../transfer_sparse/Pairwise.lean)在受支持格式中以成对差界收紧原半径。|相反半格写回的例子把界从 3 降为 0。更紧的界本身不减少一次推理，仍要计算两侧值和核验证据。未移植任意符号搜索。|
|04 [QEBVerif 2212.02781v2](https://arxiv.org/pdf/2212.02781v2#page=10)，算法 1–3、定理 1、§4.2|对齐尺度，区分输入扰动、参数变化、取整、截断及写回。[Pairwise.signedOutput](../transfer_sparse/Pairwise.lean)和[Interval.writeBound](../transfer_compact/Interval.lean)按已给格式核查。|原定理的无符号隐藏激活条件不能跨用。缩窄位宽要付额外转换、拒绝与宽字验证费。若另用混合整数验证，搜索代价也应入构建账。|
|05 [ACDC 2304.14997v4](https://arxiv.org/html/2304.14997v4#S3)，§3 算法 1|只借逐项试删及回退。[Prune.retained](../transfer_sparse/Prune.lean)和[Cut.transfer](../transfer_sparse/Cut.lean)按原输入和固定原参照逐头再验，不累计放宽与上一个候选的差。|原文样本平均 KL 阈值不能保证受保护决策。所有试删和失败重放都要收费。某支路还有其他消费者时不能直接扣除它的计算。|
|06 [CD-T 2407.00886v3](https://arxiv.org/html/2407.00886v3#S3.SS3)，§3.3 式 16、附录 B.2|归因可作人工复核的候选顺序。实际证明只用[Prune.trials、charge](../transfer_sparse/Prune.lean)所计的给定顺序和独立检查，未证明 CD-T 的归因公式。|绝对贡献不区分增减，不能代替干预。若按此排序，分解、排序及全部输入的处理另计。|
|07 [Robustness Verification for Transformers 2002.06622v2](https://arxiv.org/pdf/2002.06622v2#page=5)，§3.3、附录 C|跨位置乘积必须联合传播，归一化需正分母。[Pairwise.bilinear](../transfer_sparse/Pairwise.lean)、[Kernel17.numerator、distortion、masked](../transfer_contract/Kernel17.lean)限定同一可见集合。|换掩码能在相同打分下改变输出。核对头、位置与缓存版本要收费，不能把单行证明直接乘层数当成全图认证。|
|08 [Transformer Approximations from ReLUs 2604.24878v1](https://arxiv.org/pdf/2604.24878v1)，引理及定理 4.1、附录 A|**方向对照。** 从给定 ReLU 到注意力。仅采用按输入盒、误差和参数尺度分项记录的做法。[Capacity16.exactCurve](../transfer_sparse/Capacity16.lean)来自另一项独立的有限整流对构造。|方向不可倒置。即便深度和宽度增量有限，尺度所需位数及每步访存也可能增加。|
|09 [Approximation spaces 1905.01208v4](https://arxiv.org/pdf/1905.01208v4)，定义 2.4、引理 2.14、3.1、定理 3.8|在指定函数范数、激活和定义域下比较网络类。借用分开计层、节点和非零连接的原则。[Capacity16.fields、forced](../transfer_sparse/Capacity16.lean)限于已声明的整流头。|函数类嵌入不提供某个教师的构造算法。用于实现的地址、跳接、标头、每次读取和共享图存活区仍须计量。|
|10 [Deep Neural Network Approximation Theory 1901.02220v4](https://arxiv.org/pdf/1901.02220v4)，命题 III.2、III.3|固定有界输入盒，用平方逼近及极化构造实数乘法器。与[Kernel17.scaledDot](../transfer_contract/Kernel17.lean)的受检整数等价分开。|同一输入盒中点积可按乘积项数累加误差。临近舍入边界时，微小偏差即可改变表地址。须单验分界距离，另收精度、分支与核证费。|

## 2　容量、拟合、材料和业务路径

|编号和原文位置|移用的条件与已有证明|对同等任务开销的限制|
|---|---|---|
|11 [Yarotsky 1610.01145v3](https://arxiv.org/pdf/1610.01145v3)，定理 1、3、4|**量词对照。** Sobolev 单位球最坏逼近依赖维数、光滑性及选权连续性。[Bandwidth.floorFromRows](../transfer_contract/Bandwidth.lean)另对固定域、共同读者、无额外旁路且严格分离的一头读数给出二值读取下限。|多个数值都可能选中同一个动作。数值下限不能直接拿去证明行动所需读数、存储字节或必需时间。|
|12 [Distillation Scaling Laws 2502.08606v2](https://arxiv.org/pdf/2502.08606v2)，§4.2–4.4 式 8、附录 A|**经验对照。** 固定任务、监督和候选族。原文英语语料上的交叉熵拟合不进入证明。[Fitting.required](../transfer_contract/Fitting.lean)从已认证目标、字典和正单价推出条件项数下限。|总体平均改善可同时恶化特定受保护项。按出现次数定价与共享存储是两个成本模型，改变口径须重算。|
|13 [Neural Networks are Convex Regularizers 2002.10553v2](https://arxiv.org/pdf/2002.10553v2)，§2–3 定理 1、备注 3.1–3.2|原双层标量模型需要相应正则化和足够宽度。固定秩才有相应多项式模式界。[Fitting.identity、optimal、certify](../transfer_contract/Fitting.lean)对已冻结的整流对字典检查充分条件。|整数候选可能最优却未通过该证书。`patterns` 说明独立坐标可要求指数大小的显式符号表。拟合和审查成本不可并入免费初始化。|
|14 [Global Optimality Beyond Two Layers 2110.05518v2](https://arxiv.org/pdf/2110.05518v2#page=16)，§2 式 5、附录 A.4 式 18、24|**拒用逐项等价。** 逐项施加第二掩码和对带符号总和判号不等价。[Fitting.column、six、maskGap、target](../transfer_contract/Fitting.lean)核离散代数。[六点原式对照](../transfer_contract/Fitting.md)给实数推导。|限定原版字面逐项式和无偏置条件，目标下界 1/12，高于原构造可行值 1/16。不能以省去连接的方式改写允许类。结论不涉及总和掩码的其他算法。|
|15 [Tokenizer 信息论 2601.09039v1](https://arxiv.org/pdf/2601.09039v1)，§IV 图 4、§VI 式 1|字节率和词频熵仅描述语料。[Meaning.injectiveOn、sufficient](../transfer_contract/Meaning.lean)分别检验原件往返和任务键的充分性，[Schema17.liftRows](../transfer_contract/Schema17.lean)还验必填字段和关系端点。|正规化若抹平法律意义不同的符号，短码不能恢复区别。原文、位置映射、词典、解码和关系核验都要计量。|
|16 [数据选择与容量 2608.13721v1](https://arxiv.org/pdf/2608.13721v1#page=9)，§3–4、定理 6.2 式 10、A.9|**拒用无条件标签投影。** 固定原标签，单列输入 (1,1)、教师 (0,1)、学生仅取第一轴，驻点为 1，投影公式给 0。[Meaning.projectionGap](../transfer_contract/Meaning.lean)只证离散打分差，[梯度细节](../transfer_contract/Meaning.md)为纸证。|用 `cover`、`once`、`transfer` 取每个核准键一份，需先验全部组内记录。没有重复键时不会省去代表。不能按样本似然删掉合法轨迹或把同源变体当独立检验。|
|17 [Attention I/O 2402.07443v1](https://arxiv.org/pdf/2402.07443v1)，§2.1–2.3、定理 3.1、4.8|精确全注意力在两级存储、给定快层和算法模型下的搬运界不覆盖单行近似。[Kernel17.reuse、issuedTraffic](../transfer_contract/Kernel17.lean)只比较同布局且可常驻时的发射。|[Issue17.dotBill、metered、buildBound](../transfer_contract/Issue17.lean)另计全部后缀、表探测、预检拒绝和建证。[Charge17.calibrate、pay](../transfer_contract/Charge17.lean)再计删行校准和整树。切换归约次序可改变溢出判定。|
|18 [τ-bench 2406.12045v1](https://arxiv.org/pdf/2406.12045v1#page=4)，§3 图 2、Reward、Pass^k|用业务结果评估多种操作。只比数据库和答复内容可能漏掉未获授权的操作。[Journeys.offered、sound、complete、terminal](../transfer_contract/Journeys.lean)把合法、首个成功、完整历史与终态义务串联。|多个合法路径可通向同一终点。实际走一条的开销、全部路径的留证开销、独立重复的开销不可混用。只要一次成功与每次均成功也须区分。|
|19 [Safe Reinforcement Learning via Shielding 1708.08611v2](https://arxiv.org/pdf/1708.08611v2)，§4–5 假设 1、§6.1|环境抽象必须可靠。只借先限动作、再核后继的原则。[Repair.feasible](../transfer_contract/Repair.lean)先依当前信息选择，再要求该动作的非空后继全通过。|若分支缺失，全称判断可能虚真。失败和保留判断都要计量。[Costs17.bound](../transfer_contract/Costs17.lean)约束受支持树的访问成本，不能覆盖未声明的外界或据此免除人审。|
|20 [Provable Repair of Deep Neural Networks 2104.04413v2](https://arxiv.org/pdf/2104.04413v2)，定理 4.5–4.6、5.4–5.5、6.4–6.5|冻结激活侧，单层取值侧可仿射变化。分区结果依赖区域与顶点数。本仓限于人批准的局部偏置。[Guard17.accepted、denied](../transfer_contract/Guard17.lean)及[Recheck17.revalidate](../transfer_contract/Recheck17.lean)对实际候选重验。|原分数 (5,0) 与换头后 (3,0) 同选，加同一偏置 −4 即翻转。旧批准不能复用。重签、分支复查和回退各自付费。逐值保护还需禁止替换或另证同值。|

## 3　四类产业研究在本任务中的位置

|类别|可用于已授权固定任务的部分|不能据此主张或启动的事项|
|---|---|---|
|架构、优化、数据与强化学习|01–11 对照小型有界算子与干预后的保真。12–16 约束固定族拟合及样本隔离。17–19 用于明确访存、真实业务结果和外界动作的约束。|架构模拟不推出压缩。数据筛选不能重定义任务，环境防护不等于允许在线试错或以奖励替代执业判断。|
|底层训练算法|04、10、13、14 可用于审查既有表示的数值精度、限定字典与证书。17 只在匹配的存储模型中核算相应推理工作。|这些结果没有验证通用训练吞吐或前沿预训练加速。已训练权重的历史取得与本次取证构建分列，不能把假想省下的训练开销列作单案计算节省。|
|自动搜索|01、05、06、13 对照有限、事先授权的候选集和固定核验程序。每次提出、试删、对照、失败和独立复查都计入构建费。|包含极小不保证最便宜。多次查看盲测后调参会破坏独立性。没有自动扩展模型、任务或权限的授权。|
|递归改进|19、20 对应同一业务目标下人批准的单次局部修订。沿用[Evolution.sameDomain、descent](../transfer_math/Evolution.lean)的版本约束及独立审查。每次改动重新确认适用域、证据与成本。|不能从一次审定推出无限次改善、未来业务上必然增益或自评可信。拒绝回到旧控制器不等于撤销已发生的外部写入。|

## 4　共同前提与反例的保留

- [原八项](../transfer_contract/INDEX.md)中，点态与列表三角、收益误差和决策遗憾用于辨别误差对象及决策前提。Brier 超额、纯银盲点、混合偏差与有限类经验风险界都需要各自的监督或统计条件，不提供物理开销率。原证明无改动，本次不把八条都称为新总定理的直接依赖。
- [V16 与职责分工](../controlled/METHOD.md)要求先定义要素及查询，再核对哪些区别能取商。当前同答可能在下一次合法回执后分离。经验关系表征只能用于核准的预测支路。JC 的求值、人持有的事实认定与批准、完整字段登记不能由分数替代。字段全集原件未取得时，只能核已有登记的结构条件。
- Rattle 采用前轮已核的[图遍历契约](../transfer_compact/ArenaSource.md)和[逐核数值约束](../transfer_compact/NumericsSource.md)。[Shared.across](../transfer_compact/Shared.lean)区分新旧缓存，[Origin.sound](../transfer_compact/Origin.lean)核来源。实数链式法则、满足局部条件的梯度界不签发本任务的异构硬件、全图前向误差或加速倍率。
- [第十六轮反审](../transfer_sparse/REVIEW.md)的全轴单洞、同值异父、显式拼接及后验增长仍然有效。`Saving.strict` 比较基础费，`Balance.strict` 另有单后继及规模条件。两者都不能从两份上界推出某候选实际减少计算。[第十七轮反审](../transfer_contract/REVIEW.md)保留空审批、逐值保护、左右归约、丢失分支、隐含答案及原文两处反例。版本变化时必须重新核对这些条件。

同一任务的账目须固定原始输入、回执支持、同一批次、比较单位和证据保存要求。对任一必须满足的资源限额应单独验收。即使总用量较低，也不能抵消权限或义务受损、峰值超限或关键路径期限不符。

## 5　本轮新增的实际落点

- 01–04、07、10–11 对应 [Cover18.derive](Cover18.lean)、[Graph18.refineGraph](Graph18.lean)、[Extract18.synthesis](Extract18.lean) 和 [Prune18.valid](Prune18.lean)。逐门包围、算子插值和删减误差是本仓构造。没有把这些文章的优化或实验证据转换为完整教师保真证明。
- 05–06 只影响候选来源的区分。此处 [Zero18.preserve](Zero18.lean) 和 [Slice18.relocate](Slice18.lean) 直接证明值及地址，不靠采样归因。08–09 的方向和函数类限制保持。
- 12–16 仍受原容量、拟合、表征和分组限制。本轮 [Closure18.framed、whole](Closure18.lean) 另封整包输入，端点采样只对指定原子，不使用成功答案。
- 17 对照 [Meter18.recorded](Meter18.lean) 与 [Delivery18.carry](Delivery18.lean) 的实际调度。18–19 对照 [Routes18.replay](Routes18.lean) 与 [Rescue18.terminalGoal](Rescue18.lean) 的终态。20 的局部修复义务见[正文第六节](METHOD.md)，新程序不能借用旧程序的审批。
