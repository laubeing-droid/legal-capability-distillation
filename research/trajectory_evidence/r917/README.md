# R9–R17　公开候选数学核验

**核验结论**　旧规则缓存可以在明确条件下局部更新，受限询问可恢复单个合取门，回退开销可以精确分账。原稿关于抗辩早停的必要条件被两组反例推翻。合成替代值的数量不足以说明真实人的匿名性。没有据此认定模型能力、法律事实、工具真实性或实机节省。

[公开原件 27–33 与协调审查](https://github.com/laubeing-droid/legal-capability-distillation/tree/0e3b77a71fd46d0345c6e7f8ac37b58f439b7c8e/research/transfer_unified/purpose-theory/r9-r14-handoff) · [续批 34–37 与协调审查](https://github.com/laubeing-droid/legal-capability-distillation/tree/fa3c0b668da2d71ce9577b99d8feefa309fb40ff/research/transfer_unified/purpose-theory/r15-r17-handoff) · [交接一](https://github.com/laubeing-droid/legal-capability-distillation/issues/1#issuecomment-8247541487) · [交接二](https://github.com/laubeing-droid/legal-capability-distillation/issues/1#issuecomment-8247797004) · [原 1477 项](../r78/README.md)

[九件摘要](input.sha256)与[六件摘要](delta.sha256)按两份冻结提交分别核过 Git 对象和 SHA256。两份原清单的 SHA256 分别为 `a4f4344e26d3d32cd730a9c53e27b646136a852e67270e25789c99297c113b89`、`4def232a55e40b86ca7fc975b840c523db6fa6f3ffd2018f76b8a4cb48e14027`。原始陈述保留在上述版本，没有以修订稿改写历史。33 号账列的 JC、建模及理论三仓锚点沿用原账口径。本轮复核所列脱敏数学材料和 T23 的公开结题记录，未对三仓实现作全量重验。

## 何处成立，何处须修正

| 原稿主张 | 实际核验及限制 | 证明源码与新增公开声明数 |
|---|---|---|
| R9-1/3 时钟路由与两探针识别 | [双端点分段和截止日分离](Routing.md)。固定三类的细标签一次已可分，粗化后两次仍可碰撞。授权与可问性须外验 | [Route9](../../trajectory_verification/r917/Route9.lean) 9 |
| R9-2 规则变动后只重推局部 | [正 Horn 规则丢弃失效推导后与全量闭包相同](Routing.md)。要纳入新旧依赖及替代支持。一般稳定扩张有反例 | [Horn9](../../trajectory_verification/r917/Horn9.lean) 9 |
| R10-1/2/3 跨文书、迁移与截断 | [固定优先级、有理乘积律及正增量下两条递推同值](Transfer10.md)。仅类型正确或没有专用常量均不够，旧域零错可漂移至全错，尾层稀疏度低估费用 | [Transfer10](../../trajectory_verification/r917/Transfer10.lean) 25 |
| R11、R13-3 幂等、纠参和自主完成 | [同键写入、带证书的团消去和同母体得分](Protocol11.md)。普通未命中不准重发，潜能只界定获准消去次数，回调和剩余失败均要记账 | [Protocol11](../../trajectory_verification/r917/Protocol11.lean) 23 |
| 批验独立反审 | [逐键检查会漏异键写或忽略替代通知，增封闭域与逐项入账检查](Protocol11.md)。仅约束实际给定的事件列 | [Scope17](../../trajectory_verification/r917/Scope17.lean) 3 |
| R12、R14-1、R17-1 分拆、超付与共享限额 | [净额与欠款分开后各有闭式](Balance12.md)。严格虚增另需后段正利率。共享池保证顺序分配安全，不保证全局最优 | [Balance12](../../trajectory_verification/r917/Balance12.lean) 29 |
| R11-3、R13-1、R17-3 完整资源账 | [有符号分组差额、有限协方差包络、时槽上下界与驻留峰值](Tail.md)。只取最坏回退费会错拒，仅凭正相关不能推出均价必低估，带宽停顿可击穿工作量上界 | [Tail13](../../trajectory_verification/r917/Tail13.lean) 12 |
| R13-2、R17-2 函数决定性 | [实际读取路径复用与给定表全对核验](Dependence.md)。局部单翻会漏 AND，受限域可能没有单键见证，换规则须重验 | [Trace13](../../trajectory_verification/r917/Trace13.lean) 12 |
| R14-2/3、R17-3 日历和文书 | [两次顺延严格分开的充要条件和闭合句柄检查](Calendar14.md)。不能外推未知假期或开放文本的实质正确性 | [Calendar14](../../trajectory_verification/r917/Calendar14.lean) 23 |
| R15-2、R16 §2 排序和停查 | [复用旧排序定理，正前缀下补必要性和总调查收益界](Inquiry15.md)。相关门与两问异或均有反例 | [Inquiry15](../../trajectory_verification/r917/Inquiry15.lean) 13 |
| R15-1、R16-1 脱敏 | [询问族分离性、纯标称操作与固定规则分支](Privacy16.md)。任意多合成替代仍可能只有一个真实人。一般维消元草稿未通过，保留失败说明 | [Privacy16](../../trajectory_verification/r917/Privacy16.lean) 23 |
| R17-2 潜伏合取门 | [可执行二分剥离，至多 1+r⌈log₂ M⌉ 次合法询问](Dependence.md)。只含一个非空门或无门。非全域可问时须证明可分性 | [Group17](../../trajectory_verification/r917/Group17.lean) 8 |
| R16-2、R17-4 早停与抗辩 | [防卫近似逐轮充分，给定非空补全表可逐世界验见证](Frontier.md)。依据可替换，攻击与防御可共享事实。原必要性失败 | [Frontier17](../../trajectory_verification/r917/Frontier17.lean) 11 |

各模块依据不同的契约。合并导入检查保留已有声明，但不等于证明这些前提在同一实物上同时成立。特别是旧 `Joint78` 的有限表比较仍限于其原域。新批验、有限传感、规则更新、给付和费用模块没有自动接管该表的上游取证、权限控制或写入。要用于真实办理，须另核同一任务的目标、签名版本及完整输入、原始端口与可问范围、实际终态和全部成本。统计口径严格区分自主、回调与失败。

## 交叉复核与独立反例

* [路由、闭包、读取、费用和抗辩](review-root.md)附可单独送入 Lean 的例子，包括错误旧缓存、同键冲突、无效编号以及未触发潜在费用无法从实际账中读出。
* [异步消息、前置门和总信息价值](review-agency.md)保留对逐键投影与指示门的原始质疑。Scope17 的增加不回写已审的 Protocol11。
* [金额、文书、隐私和探针](review-peer.md)另查跨期余额、来源覆盖等级、候选可行性及单门假设失效。合成构造只能说明推理边界。
* [独立脚本](adverse.py)用有限枚举、分数运算及另一种图遍历核对 [输出](output.txt)。例如 65,536 组小型新旧快照中 8,272 组实际保留了至少一个区外真值。数字用于发现反例，不作为证明、运行提速或真实案件数。

## 机器核验与回读

[核验提交 cf3fdd1](https://github.com/laubeing-droid/legal-capability-distillation/commit/cf3fdd1b89e96d72773520db2465f431a69d4a7a) 的 [16 件文件](code.sha256)分别回读。原门禁不变，新 [r917.sh](../../trajectory_verification/r917.sh) 追加检查 13 个源文件、旧门禁与材料清单、编译诊断、声明顺序、公理依赖和 fresh 重放。原 1477 项输出须为逐字节前缀，追加 [200 项](additional-axioms.txt)含形式反例。合并后 1677 个唯一公开声明的 SHA256 为 `0f64aa5c80b35daaf19a1897a4e52b837ac7cd01038274eea551377e95d4639a`。逐项依赖限于标准 `propext`、`Classical.choice`、`Quot.sound` 的子集。

[本地 fresh 原始输出](local-fresh.log)对应最终合并模块，内核重放退出码为 0。该单行输出只标记重放入口，远端成功另以同一任务的完整状态和结束标记核对。

[CI 52926392481 / job 163858431335](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52926392481/job/163858431335) 的 [10 个步骤全部通过](52926392481/job.json)。回读的原始 job 日志为 291114 字节，SHA256 为 fabe7ebc5f9665b57a98a16644a91699071b8fe9398ca7d80ec3c515f4a3a46b。保留逐行原始时间戳和换行，不转发运行器环境与无关路径。[截取清单](52926392481/segments.json)使用原始日志从 1 开始的闭区间行号。

| 原始记录 | 行号 |
|---|---|
| [冻结 A 的三段输出和内核回执](52926392481/lean.log) | 223–2543、2548–2549 |
| [G20 合并输出和内核回执](52926392481/g20.log) | 2565–2725 |
| [R3/R4、71 条依赖和 Review34 重放](52926392481/r34.log) | 2746–2828 |
| [R7/R8、94 条依赖及 Review78 重放](52926392481/r78.log) | 2853–2960 |
| [R9–R17、200 条依赖及 Review917 重放](52926392481/r917.log) | 2990–3206 |
| [运行器的 checkout 兼容性提示](52926392481/runner.log) | 3218 |

原日志中有一条 checkout 的 Node.js 运行时弃用提示，出现在证明重放之后。五个证明段均未见编译错误、警告或 sorryAx。远端作业验证的是上述代码提交，随后仅增加此证据目录。

## 复核命令

在本目录离线核对。持有完整 job 日志时可将其路径作为 `verify.py` 的唯一参数，再比对原始摘要和全部截取字节。持有两份冻结材料时，在相应目录分别对本页的 `input.sha256` 和 `delta.sha256` 执行 `sha256sum -c`。此前各批证据目录对工作流文件也有冻结摘要，单独复核旧版须使用相应证据提交。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -IB verify.py
python3 -IB adverse.py | cmp - output.txt
cat ../../trajectory_controlled/rectified/local-axioms.txt ../g20/additional-axioms.txt ../r34/additional-axioms.txt ../r78/additional-axioms.txt additional-axioms.txt | sha256sum
~~~

核对源码需已具备固定的 Lean 4.30.0、leanchecker 和既有八条证明源码。按[工作流](../../../.github/workflows/trajectory-proof.yml)的固定版本设置 `LEAN_BIN` 与 `LCA`。在本批代码或证据提交的干净仓库根目录执行下列命令，所有入口使用同一构建目录。

~~~bash
set -euo pipefail
log=$(mktemp)
bash research/trajectory_verification/frozen-a.sh | tee "$log"
test "$(grep -c '^Build directory ' "$log")" = 1
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
bash research/trajectory_verification/joined.sh "$dir"
bash research/trajectory_verification/r34.sh "$dir"
bash research/trajectory_verification/r78.sh "$dir"
bash research/trajectory_verification/r917.sh "$dir"
~~~
