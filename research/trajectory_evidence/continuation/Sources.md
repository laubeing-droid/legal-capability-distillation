# 原命题、已用前提及未迁移部分

## 原有公开证明

本批沿用[公开冻结交接](https://github.com/laubeing-droid/legal-capability-distillation/tree/91e4cb0fe3b95bdb5ddd714ce6c40ca7b19321a5/research/transfer_unified/purpose-theory/r19-r21-handoff)、[六件摘要](input.sha256)及 [A 线前批归档](../r1921/README.md)。每个新增模块直接导入原有声明或其后继。表中结论都限于模块所定义的输入。

| 依据 | 原结论或待核问题 | 本批处理与限制 |
|---|---|---|
| 40 §1、42 §4.2(1)，Watch19、Seal19 | 一拍后索引、缓存和待发队列仍可用，续期须匹配父规则 | SeriesWatch 以正确初态起步，在给定有限分叉上逐帧归纳。日程相等按多重集，不含跨分支义务身份 |
| Trace13、Watch19 的键投影 | 旧成功读取能否支持新快照，哪些键必须保留 | ReadSupport 对已知缺失、重复询问、休眠分支和守卫切换给出可计算的区分。无约束积域才有此处的全局最小结果依赖结论 |
| 41 §1、42 §4.1、Core20、前批 Boundaries 中的整库推论 | 已有包含极小冲突核，整库恢复仍是独立问题 | CoreRepair 用向下封闭证明击中全部极小核的充要性。显式列全背景表、固定保护位和非负可加费用下可列出所有按费用再按件数最优的排除建议 |
| 41 §2、Inquiry15、Frontier17、Witness18、Port18、Choice20、Repair78 | 可观察的行动、路径许可、风险和信息价值分别有条件 | LawfulTree、RiskValue、ObserveValue 把完整候选树、直接合法端口、实际观察日志、行动、逐段账和每组风险接在一起。保留所有并列最优者。原 Choice20 的多目标前沿继续有效，本批另设明确线性效用，不能代替全部偏好 |
| 40 §1 与 41 §2 的跨步接口 | 能回放选择不保证增量记录、时钟、写权限相容 | AuditTrace、PolicyDiary、FieldGate 对同一执行的动态证据、选路记录和限定写入协议逐步核验。一般解码器的额外写入反例仍保留 |

## 已核对的八份数学源码

核对 [legal-math-modeling 固定提交](https://github.com/laubeing-droid/legal-math-modeling/tree/806f60d020e53120e5c47ceae3738b72d0e0cd1f/proofs/lean/juris_lean/JurisLean)。逐件按该提交的 Git 对象核对长度与内容，另留 [SHA256](math.sha256)。下列文件是命题来源和去重依据。新模块使用当前 A 线的 Lean 导入闭包，无需装入另一套库。没有在本轮重编另一仓，未声称两个仓的模型已经形式等价。

| 源码与定位 | 已有工作 | 接线或保留边界 |
|---|---|---|
| [条件信息](https://github.com/laubeing-droid/legal-math-modeling/blob/806f60d020e53120e5c47ceae3738b72d0e0cd1f/proofs/lean/juris_lean/JurisLean/Candidates/U06_4ConditionalInformation20261031.lean#L218) 218、253 | 固定非空行动集的条件期望上界与下界，允许忽略信号时的稳健单调性 | `comparison` 在有费用和合规约束的可执行树上构造“可不问”的实际包含关系。`anchorFails` 区分全行动锚点与合法停机 |
| [风险评价](https://github.com/laubeing-droid/legal-math-modeling/blob/806f60d020e53120e5c47ceae3738b72d0e0cd1f/proofs/lean/juris_lean/JurisLean/Candidates/U06_6OriginalRiskEvaluation20261102.lean#L34) 34–46、130–150 | 各分支概率与可积性、最坏期望损失、受限集合最大最小和空集判据 | 只取有限非空等权行组。用执行日志实际计算损失、筛选全部树、保留并列者。没有推出外部概率测度正确 |
| [期望效用](https://github.com/laubeing-droid/legal-math-modeling/blob/806f60d020e53120e5c47ceae3738b72d0e0cd1f/proofs/lean/juris_lean/JurisLean/Candidates/U06_2OriginalExpectedUtilityInstances20261101.lean#L57) 57、106、161 | 分支费用只计一次，线性风险中性比较需正斜率等条件 | 本批把逐问费用与原路径费用分列。收入下端采用线性计量，不推广伯努利阈值到任意适应性策略 |
| [风险控制](https://github.com/laubeing-droid/legal-math-modeling/blob/806f60d020e53120e5c47ceae3738b72d0e0cd1f/proofs/lean/juris_lean/JurisLean/Candidates/HarnessRisk20261027.lean#L49) 49、90 | 零分母为未识别，自适应事件上界要有条件风险控制 | `emptyReject` 在执行入口拒绝任意空组。组平均损失没有偷换为连续重试的事故概率 |
| [策略求值](https://github.com/laubeing-droid/legal-math-modeling/blob/806f60d020e53120e5c47ceae3738b72d0e0cd1f/proofs/lean/juris_lean/JurisLean/Candidates/PolicyEvaluation20261027.lean#L29) 29、88、151 | 逆概率加权和未支撑部分的观察缺口 | 直接计算给定后果表，不做无支撑行动的离线因果估值。未观测的后果不能用编造的行补齐 |
| [实测策略](https://github.com/laubeing-droid/legal-math-modeling/blob/806f60d020e53120e5c47ceae3738b72d0e0cd1f/proofs/lean/juris_lean/JurisLean/Candidates/MeasuredPolicy20261027.lean#L124) 124、183 | 实际测量的读取、许可和基于数值界的选取 | 复核直接授权端口和日志。这里没有测量分布、策略置信界或现实许可结论 |
| [对评分的响应](https://github.com/laubeing-droid/legal-math-modeling/blob/806f60d020e53120e5c47ceae3738b72d0e0cd1f/proofs/lean/juris_lean/JurisLean/Candidates/PolicyResponse20261027.lean#L22) 22–37 | 同分的两个选项可以有不同质量 | 评分前逐行核前提、订单、缺口、调用与权限。前提系统自身的业务完整性仍独立 |
| [后果效用](https://github.com/laubeing-droid/legal-math-modeling/blob/806f60d020e53120e5c47ceae3738b72d0e0cd1f/proofs/lean/juris_lean/JurisLean/Seams/UnifiedUtility.lean#L78) 78、85 | 保持后果的改名不改变效用 | 以路径下端和实际费用估值，保留命令、证据和权限。没有用显示名相同推断命令或后果相同 |

上述各原件的条件彼此不能替代。完整反事实结果、授权目录和时钟曾经真实存在，需要独立证据。有限模型上的一致性不提供这些事实。
