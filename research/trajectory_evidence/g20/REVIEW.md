# G20 两批候选的独立复核

**冻结小例被否定。** 计算式和案例都沿用作者给定的值。即使不讨论真实性能，只检查原图自己的执行规则，名义成功输入也无法输出。保留[首版](https://github.com/laubeing-droid/legal-capability-distillation/tree/78872fe89ed2aeed3a509780a340aee6ac8433c0/research/transfer_unified)及[最终交接件](https://github.com/laubeing-droid/legal-capability-distillation/tree/3353a94184dbe893b4108e6d76fbc4969636e359/research/transfer_unified/final-handoff)的失败记录。两版都没有取得真实教师接替、同域泛化或实机减耗证据。

## 被否定的具体命题

原名 compiledMiniTransformerWhiteBoxClosureWitness20。两个版本的命题正文与[修复稿 draftWitness20](../../trajectory_verification/g20/Closure20.lean#L2123)统一空白后，SHA256 均为 7966e704f4cf3949e5c65b99c351e3ce55168a91971f39f82eef0e94f0e9e1ea。23 个合取项原样保留为命题。[draftWitnessRejected20](../../trajectory_verification/g20/Closure20.lean#L2181) 用第六项的矛盾证明整个合取为假。其余诊断独立计算，未据此把每一项都判假。下表为 Lean 结果。

| 检验 | 实际结论 | 可定位证据 |
|---|---|---|
| 输出头 | 稠密 16。两个因子尺寸为 2×1 和 1×2，按冻结计数器得到 1×(2+2)=4，残差 0，省 12。计数与原稿的 3 冲突。 | [actualSlicedCharge20](../../trajectory_verification/g20/Closure20.lean#L2073) |
| 图及内部边界 | 89 节点，结构和拓扑均合格。以零为起点，输入 #[4,0] 在节点 64 读取父 63 的值 6，超出 [-4,4]。#[5000,0] 在节点 2 读取父 0 和 1，5000 超出 [-512,512]。受检结果均为 none。 | [firstRejectionIff20、rejectedOperands20、wellFormedYetRejected20](../../trajectory_verification/g20/Closure20.lean#L2195) |
| 主路义务 | 在这张图、原分类与该批次下，不存在能让全部主路受检返回指定结果的输出函数。第一份名义输入已足以反驳。 | [draftPrimaryObligationImpossible20](../../trajectory_verification/g20/Closure20.lean#L2233) |
| 数值 | 跳过检查时槽 87 和 88 得到 210 和 −210。它们不能用于签发成功。按冻结公式算出的误差预算 E=110，与草稿所列 80 冲突。受检图没有输出，未测得教师偏差。2E=220 恰好等于原阈值，严格小于判据失败。 | [uncheckedOnly20、draftMarginFails20](../../trajectory_verification/g20/Closure20.lean#L2245) |
| 教师标签 | 名义案与所谓教师错误修复案给出相同的 #[4,0]，教师动作分别为 [0] 与 [1]。不存在只读此数组的确定函数同时生成两种标签。额外上下文若能区分两案，必须出示并计入输入。 | [labelMismatch20](../../trajectory_verification/g20/Closure20.lean#L2085) |
| 费用范围 | 原模型词表为 8，计价词表为 2048。只令计价词表一致，单案账面差从 2379874 变成 290914，低于原门槛 1500000。 | [priceScopeMismatch20](../../trajectory_verification/g20/Closure20.lean#L2112) |

费用是规格的离散刻度。下表固定其余输入，第二行仅作口径敏感性核对，未改动原件。

| 计价词表 | 主路候选上界 | 主路参照下界 | 批次候选含一次性费用 | 批次参照 |
|---:|---:|---:|---:|---:|
| 2048 | 747432 | 3127306 | 25336242 | 46909686 |
| 8 | 747432 | 1038346 | 12871842 | 15575286 |

两行的批次表达式均为候选较小。主路条件已在该实例失败，不能把两行当作同案成功执行的节省量。16 个位置含重复案例，也不能算 16 个独立盲测。

## 能用于能力接替的条件结果

[openTransformerWhiteBoxToControlledEndToEnd20](../../trajectory_verification/g20/Closure20.lean#L1395) 组合的是带前提的证书。它没有通过小例实例化。下列边界在后续引用时必须一并保留。

| 模块 | 可复用的数学内容 | 仍需独立提供的条件 |
|---|---|---|
| [Transport20](../../trajectory_verification/g20/Transport20.lean) | 核对操作、参数和回执的接纳条件。按业务判据保留原有成功，再修复至少一个失败，可严格提高同批成功数。 | 签发身份、提交时授权和实际顺序。保留成功与新修复达标必须分别验证。不能从标签给定推得模型学会了动作。 |
| [TeacherSufficiency20](../../trajectory_verification/g20/TeacherSufficiency20.lean) | 给定同一隐藏向量，抽取合法行保持相应读数。在整数盒上，矩阵乘积残差的最坏坐标误差可用盒半径乘最大行绝对和精确刻画。 | 合法行是否覆盖所有有效行为、隐藏向量能否算到、因子从哪里来、输入是否落盒。行号合法和长度限制不能证明覆盖。对角任务的下界只覆盖指定构造。 |
| [AttentionDAG20](../../trajectory_verification/g20/AttentionDAG20.lean) | 整数参考运算、注意力图拼接、分母正性、逐坐标差界以及给定观测限制下的遗漏反例。 | 非空可见项、指数采样峰值与范围、误差标定、每步合法区间、拼接向量差 hCatClose。整数折线与真实浮点教师之间还需逐项证据。 |
| [TransformerStackDAG20](../../trajectory_verification/g20/TransformerStackDAG20.lean) | 拓扑、结构计数、盒内门控前馈语义、交叉项与给定误差轨迹上的严格余量判据。 | hTrace、hFinalLNClose 和 hSrcCalib 等要由同一源图及实际读数证明。可构图、可受检执行、与教师相符是三项不同义务。 |
| [GeneralizationCost20](../../trajectory_verification/g20/GeneralizationCost20.lean) | 有限加权集合上的二阶矩越界界，带回退惩罚与一次性构建的条件费用比较，算量和执行时间次序倒挂的反例。 | 支持集、二阶矩、惩罚上界、授权失效触发的救援、真实硬件标定、人工量及实际开销。按同一成功口径核对全部支路。 |
| [Closure20](../../trajectory_verification/g20/Closure20.lean) | 对接旧六性证书、操作回执、任务成功计数和费用声明。保留最终稿 12 个字段及首稿独立的旧向量比较。 | hAllCert、hPreserves、hWhiteBoxMargin、hPrimaryCases、hFallbackCases 等仍是输入。worldBatch、业务策略、成功布尔值和费用分类需要同案逐条绑定。 |

## 两版变动与修复范围

- 最终交接只替换注意力、总证书两组源码与规格。注意力零点采样结论增加下界 1，点态界去掉未用的键值行数相等假设，长序列下界去掉可由保留槽数严格小于 S 推得的正长度假设。更新小例的范围投影。最终交接原件 Closure20 第 2208 行仍使用旧投影，解压[原始失败记录](rejections/3353a94-Closure20.log.gz)并定位 Closure20.lean:2208:42 可核实。
- 最终联合证书增加有限加权越界与惩罚条件。反例改为任意正批量下的时间反转以及任意深度的增益序列。首稿候选向量的两个 20 与新稿两个 0 不同，旧比较另存为 provisionalCostVectorComparison。修复稿 Closure20 第 1191 行的旧注释仍写 11 个字段，实际为 12 加 1，以结构体和字段核对结果为准。新旧命题都保留，未把两行当成同一向量。
- 校正了依赖类型重写、积与商的符号、拼接索引和归纳余项等证明。TeacherSufficiency20 的 packCube20 将重复的递归值绑定一次，findSeqIdx20 的空域分支显式消去矛盾。注意力与堆栈的既有执行定义沿用。总证书的受检步骤按操作分支证明，成功数严格增加按列表归纳。具体实例归约提高局部递归和心跳限额，使用 Lean 内核。
- 同名声明的标准公理集合相同，不能作为两版命题相同的证据。[compare.py](compare.py) 对两批分别核验输入摘要、公开陈述、证书字段和被否定命题正文。文本比对只适用于这些冻结文件，不代替证明或底层定义审查。

## 独立反审算例

下列内容为按源码定义的手算和阅读结论，未计入新增 Lean 声明，也没有运行真实案件或模型。

1. **回执同号。** 在 Transport20 的碰撞试件中，仅改变派发对象的 cursorStep，操作、参数和 UID 不变。单个验证器未读取这个字段。跨步复用还要依赖外层游标、版本与唯一性约束。12 桶示例的最优决定只取决于奇偶，1 位就能区分，4 位是该编码的充分容量。
2. **窗口丢最大值。** 整数衰减采样取 [0,2,2,3,4]，分数 [2,1,0]、载荷 [0,0,6]。全行权重 [4,3,2]，四舍五入得 1。删掉第一项仍用旧权重得 2，重算最大值后的权重 [4,3] 得 3。删项分子与分母的界需要证明仍对应新行。限制活跃对数也没有消除构造掩码时的全长过滤。
3. **内置注意力与完整聚合。** 两词、单维、两分数为零、值为 (2,6)，单位尺度与单位权重。堆栈的简化内置构造按词分别除以 2 得 (1,3)。两查询同时可见两键并完整聚合应为 (4,4)。不能用前者认证后者。另一个边界是奇数维旋转，维数 1 时无旋转对，成对增益为 0，但尾坐标原样通过，实际增益为 1。
4. **回退反转。** 另一个 GeneralizationCost20 合成批次的刻度为 10450 + 14×90696 + 1666168 + 162 = 2946524，参照为 4147446。将一个主路换为第二次回退，候选变为 4521996，反超 374550。该例与上表用不同规格，不能合并。若授权撤销发生在盒内，特征距中心可以为零，仍可能回退。
5. **新增方向的限度。** [目的映射](https://github.com/laubeing-droid/legal-capability-distillation/blob/3353a94184dbe893b4108e6d76fbc4969636e359/research/transfer_unified/final-handoff/G_PURPOSE_MAP.md) 给出待检假说。盒内零错仍需真值覆盖。正交可逆变换保秩。顺序删除的包含极小性不能推出全局最小。负例增加可使原桶冲突并增加回退。常数时间定位地址没有支付可变长度参数的复制与验证。未将这些方向计入通过项。

最终的现实问题仍是同一授权案例能否从真实输入、教师成功记录及当时可见的回执独立形成行动，经业务验收后以更少资源完成。两批候选没有给出这组配对证据。
