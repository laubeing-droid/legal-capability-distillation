# R19–R21 独立数学验收

**结论**　可以按完整的新旧依赖做增量更新，并在给定条件下得到全量重算的结果。可以从来源约束中找出不能再删的冲突核。仅让候选为固定端口推荐地址，在确定性基线可扫描全部获准地址时，新增解题数严格为零。这三项结论各有明确的输入范围。没有跑真实法律任务，也没有证明整体降耗。

[冻结交接 91e4cb0](https://github.com/laubeing-droid/legal-capability-distillation/tree/91e4cb0fe3b95bdb5ddd714ce6c40ca7b19321a5/research/transfer_unified/purpose-theory/r19-r21-handoff) · [原审查](https://github.com/laubeing-droid/legal-capability-distillation/blob/91e4cb0fe3b95bdb5ddd714ce6c40ca7b19321a5/research/transfer_unified/purpose-theory/r19-r21-handoff/COORDINATION_REVIEW.md) · [联络板](https://github.com/laubeing-droid/legal-capability-distillation/issues/1#issuecomment-8248722692) · [上批 R18](../r18/README.md) · [本批机证代码](https://github.com/laubeing-droid/legal-capability-distillation/tree/d64e72b538dabb1f0a66c4ea47fa5407620b146c/research/trajectory_verification/r1921) · [新增声明索引](PROOFS.md)

## 交接与记账范围

原件 40–43、协调初审及内层清单共六件，合计 88,962 字节。两次从固定提交按 Git 对象读取，按文件核对长度、对象摘要、[六件 SHA256](input.sha256) 及内层五项。未改写原稿。只取这批公开数学规格、原 A 线公开证明及合成反例。没有调取访谈、实务地图、私有评测、个案、模型数据或生产系统。

初始化为上批归档 `2c4bbd74dd7bc78e166f56691d14eaf6a79d4ff3`。本批仅在 `research/trajectory-controlled-candidate` 追加新模块和最后一步。R18 的实体支撑、观察策略、给定三角图输出下界、带符号扫描、同一说话人协议、候选路由、固定合取和替代反例继续使用原证明。[代码变更](https://github.com/laubeing-droid/legal-capability-distillation/compare/2c4bbd74dd7bc78e166f56691d14eaf6a79d4ff3...d64e72b538dabb1f0a66c4ea47fa5407620b146c)没有改动旧声明。

本次新增 **123 项**，其中 94 项为参数命题，29 项为固定输入算例或反例。单列的 18 个匿名审查例和三组有限核对都不计入。数量只用于核对完整性。合并导入及逐条重放没有把各项目的独立外部前提变成一个已验收的现实系统。

## 逐项判断

| 原件和问题 | 机证落点与判断 | 不可外推或尚需取证 |
|---|---|---|
| 40 §1、42 §4.2(1)　更新在办事项 | [Watch19](Watch19.md) 的 `migrate/joint/carry` 串起两套依赖、全量等价、到期与待发多重集以及下一轮前提。空桶也计费 | 所有槽位、全部变化键及规则变更必须覆盖。一个键可以命中全库。实现使用排序表，未证一般堆性能、无漏报实机指标或挽回法律后果 |
| 40 §2、42 §3(2) 和 §4.2(2)　多实例对话 | [Register19](Register19.md) 证明每行投影、不同键交换、可见时钟、确认来源、歧义分支隔离、金额状态下限和完整包误差界 | 输入可取 55 个编号，仅指定子集有积极转移。未处理项挂起。54 类的语言完备性、指代、标签真实性和法条解释均未认证 |
| 40 两个时钟场景　换期和付款 | [Seal19](Boundaries.md) 限制实际能改变的槽位、版本和租户，拦住同号跨轮付款。原额 100、附条件 80、实际 50 时按限定约定余 50 | 给定有效回报不保证已安装。登记表、整簿历史、付款角色、单位与实物凭证须另验 |
| 41 §1、42 §3(4) 和 §4.1　多源交集 | [Core20](Core20.md) 的 `certificate/allRanks` 证明 m 次试删、包含极小和任意阶冲突。含初检时逐格矩阵至多 Nm² 格，对角族 N=m 达 m³ | 成对检查会漏。核未必基数最小，不自行归责。单一候选也会误锁。背景、候选完整性与单格成本必须独立核实 |
| 41 §1　纠错与重试 | [Choice20.radius、Limits21.history](Boundaries.md) 给出距离严格超过两倍半径及逐轮剩余样本界。`Core20.unionBound` 保留漏真值和伪候选两项 | 不能用边际频率相乘，不能把总体频率界套在只选唯一输出的子样本上。无单步必败、无条件指数降错或重试必省的结论 |
| 41 §2、42 §4.2(3)–(4)　端口和增益 | [Dock20、Review20](Verification.md) 拒绝同额换角色、跨币种硬接、以发代收及获准域内冲突。强基线使纯选址的新增成功数为零 | 折算示例仅含整数倍率。真正新算子、留出组合的净增量及相同业务目标下的计算开销没有实测 |
| 41 §2　路径、类推及回退 | [Choice20、Limits21](Boundaries.md) 保留有限前沿的等价路径及带条件的多个分支。联合缺口下有局部费用 14 高于整案 10 的反例 | 候选图完备、准用依据、程序权限、最终结果及真实账均需另核。没有从假设生成正式法律证书 |
| 41 §3、42 §3(5)　逆验 | [Read20、Review20](Verification.md) 独立盲读受控记号，整稿校验理由与目录，联合检查同一组内同一事实的正反值 | 未证明自由文本语义、所有跨事实排斥、原始规格真实或反复修补总能收敛 |
| 42 §1　否定前提及替代补证 | [Guard21、Permit21](Alternatives.md) 先验实际防卫资格，再筛极小行。每一层正向依据都须获权。按两侧实际结果计入新增项 | 缩减只保留指定存在性。撤回、换版、联合约束和图外攻击不得用旧缺件代替 |
| 42 §1　共享损失与组合表示 | [Factor21](Alternatives.md) 证明单真实池精确扣减及三选一独立链的 3n 个颜色槽。固定分半读取时相等约束可强制 3ⁿ 个可区分状态 | 槽数不是位数。未证一般 ZDD 线性大小、任意读取顺序的指数界或通用前 M 项生成时限。真实损失归一及清偿顺位须另验 |
| 42 §2　联合选择 | [Portfolio21](Alternatives.md) 在固定基底上完整枚举合取行的替代族，扣除基底已覆盖的工作并返回全部最优子列。r 个可选位置明确形成 2ʳ 项 | 不采用原稿的一般替代最小割推论。强制项只免效率门。验证、权限和人审不免，预测不作实收依据 |
| 42 §3(1)　观察风险 | [Limits21](Boundaries.md) 要求同一候选同时改变坐标，按去重实体核有限权重比例 | 坐标各自能变不保证共同能变。真实侧信息、条件质量及匿名性均未认证 |
| 42 §3(3)　两个时点及终态 | 继续使用 [Route9](../../trajectory_verification/r917/Route9.lean) 与 [Admission18](../../trajectory_verification/r18/Admission18.lean)。当前在办更新不写封存档案 | 旧证明分别检查公布截止和半开适用日，不自带终审时点、地域和过渡例外全套真实映射。未证明新法律适用、再审事由或司法终局性 |
| 43　交接账 | 只用作问题索引，原稿的预期复杂度与完成状态逐项复核 | 本批是应用数学候选独立复核，不更动基础理论 |

## 独立反审与复跑

* [在办与冲突核](review-watch.md)发现有效回执可以被旧入口用来替换无关规则。另有相同队列三元组二次出现、重复桶与漏候选行。
* [读取与逆验](review-dock.md)发现不完整基线虚记贡献、逐行通过而组合矛盾、无关目录项通过。
* [替代与费用](review-choice.md)复核深层越权、过早删行、固定基底漏记、平局、重复票及多池占用。
* [加强入口复查](review-seal.md)证明历史状态压缩、已消费的时钟与不同事实号互斥还存在边界。上述四段 18 例均用最终模块单独重放，退出码和诊断字节均为 0，见[逐段摘要](review-check.txt)。

以下结果是有限合成反查。没有用 Python 代替 Lean 验证，也不把枚举比例当作现实发生率。

| 独立检查 | 运行范围 | 故意减弱条件的结果或边界 |
|---|---|---|
| [时钟与寄存器](check_watch.py) · [输出](check_watch.txt) | 104,976 组快照、314,928 次对账后触发、221,184 条保序交错流均与对照相同 | 只用旧倒排且不处理结构编辑，62,548 组缓存有误。保留编辑但漏掉键 1，3,116 组有误 |
| [冲突核](check_core.py) · [输出](check_core.txt) | 9,427 个布尔矩阵，133,660 次带序试验，含 103,838 个冲突结果 | 7,920 次返回了非最小基数的极小核。求解 531,703 次，计 3,805,430 个矩阵格。独立核查遍历所有真子集 |
| [授权与收益](check_choice.py) · [输出](check_choice.txt) | 两层防卫 65,536 例中 9,056 通过。三动作 55,296 组收益比较中 10,266 组并列最优 | 只验第一层多放过 64 例。忽略固定基底使 19,776 组的最优方案集合改变 |

## 复验记录

[代码清单](code.sha256)固定 16 件文件。预检先发现新增脚本仍指向旧源码目录，改用本批目录。第二次预检的临时导入树漏掉既有八条证明所在的模块目录。接回原固定版本后，单独重建所有新模块，与首轮合并结果逐字节一致。两次问题均在推送前处理，没有调整定理前提或旧门禁。[本地全新内核输出](local-fresh.log)只记录重放入口，另核进程退出码为 0。

[新增公理输出](additional-axioms.txt)只列本批 123 项。前 1,776 项合并输出原为 133,045 字节，摘要 `8a20b6e8bd35af7ff820f70e7ce258b84cb2fdc1d1da0588641aae91a5a1c474`。保留原始前缀后共 1,899 个唯一声明，141,228 字节，摘要 `23758706c9eb978436a4865508f338a5d55cf27cb0ccaa62913e9949aa4db7a9`。每项所用公理均限于 propext、Quot.sound、Classical.choice 的子集。

[CI 52936655201 / job 163892370802](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52936655201/job/163892370802) 的 [12 个步骤全部通过](52936655201/job.json)。回读的原始 job 日志为 317745 字节，SHA256 为 b9c36d1055b67ad3d116c1da7e84fc11d320e31f04b05aa6c88c1dfd07690a96。保留逐行原始时间戳和换行，不转发运行器环境与无关路径。[截取清单](52936655201/segments.json)使用原始日志从 1 开始的闭区间行号。

| 原始记录 | 行号 |
|---|---|
| [冻结 A 的三段输出和内核回执](52936655201/lean.log) | 222–2542、2547–2548 |
| [G20 合并输出和内核回执](52936655201/g20.log) | 2564–2724 |
| [R3/R4、71 条依赖和 Review34 重放](52936655201/r34.log) | 2745–2827 |
| [R7/R8、94 条依赖及 Review78 重放](52936655201/r78.log) | 2852–2959 |
| [R9–R17、200 条依赖及 Review917 重放](52936655201/r917.log) | 2989–3205 |
| [R18 新增 99 条依赖及 ReviewR18 重放](52936655201/r18.log) | 3234–3346 |
| [R19–R21 新增 123 项依赖及 Review1921 重放](52936655201/r1921.log) | 3380–3519 |
| [运行器的 checkout 兼容性提示](52936655201/runner.log) | 3531 |

原日志中有一条 checkout 的 Node.js 运行时弃用提示，出现在证明重放之后。七个证明段均未见编译错误、警告或 sorryAx。远端作业验证的是上述代码提交，随后仅增加此证据目录。

## 离线复核

在本证据目录使用 Python 3 标准库。可给 `verify.py` 加上完整原始作业日志路径，再加已取出的固定六件交接目录，额外核对时间戳、原始行号和两层清单。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -IB verify.py
python3 -IB catalog.py | cmp - PROOFS.md
for check in watch core choice
do
  python3 -IB "check_$check.py" | cmp - "check_$check.txt"
done
~~~

从本批归档提交的干净仓库根目录执行下列命令，使用原 [CI](../../../.github/workflows/trajectory-proof.yml) 固定的 Lean 4.30.0、leanchecker、`LEAN_BIN` 与 `LCA` 原八条源码。各阶段在同一目录构建。匿名审查例在最终模块上另行执行。

~~~bash
set -euo pipefail
log=$(mktemp)
bash research/trajectory_verification/frozen-a.sh | tee "$log"
test "$(grep -c '^Build directory ' "$log")" = 1
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
for gate in joined r34 r78 r917 r18 r1921
do
  bash "research/trajectory_verification/$gate.sh" "$dir"
done
for note in research/trajectory_evidence/r1921/review-*.md
do
  sed -n '/^```lean$/,/^```$/p' "$note" | sed '1d;$d' | LEAN_PATH="$dir" "$LEAN_BIN" -j2 --stdin
done
~~~
