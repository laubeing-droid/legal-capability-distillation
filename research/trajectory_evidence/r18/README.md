# R18　可取得的证明、组合下界与共享工作

**本轮结论**　单条规则能快速核对，不代表能在线性时间内写出所有完整方案。十个互不相连的三角形就有 59,049 个极大独立集。替代路径必须分开保留，而同一笔已免除的工作只能记一次收益。共享同一项 10 单位工作的两个方案，各花 6 时，单做各净省 4，合做净亏 2。

[冻结的公开题面](https://github.com/laubeing-droid/legal-capability-distillation/issues/1#issuecomment-8248416841) · [上批 1677 项与证明范围](../r917/README.md) · [核验代码 10f7f77](https://github.com/laubeing-droid/legal-capability-distillation/tree/10f7f77492bf5c020216b6aba850289ed67d78d2/research/trajectory_verification/r18) · [相对上批的变更](https://github.com/laubeing-droid/legal-capability-distillation/compare/9db224f715eb5574f658ebc1bb00bd676213c0d5...10f7f77492bf5c020216b6aba850289ed67d78d2)

只采用第 8248416841 号公开增量、既有 A 线证明及合成数学反例。总板正文按 UTF-8、末尾一个 LF 回读两次，并保留[摘要](input.sha256)。固定合取最大权闭合按协调续单单独核对，不把它移作替代覆盖。没有将后续候选、本地地图、访谈、评测、真实账户或模型数据带入本批。没有执行训练、产品部署或设备测量。

## 已证结论和应当拒绝的外推

| 题面 | 新增结果 | 仍须独立确认 |
|---|---|---|
| R18-1 | [先归一实体再计观察支撑](Observations.md)。重复行不再放大人数，目标缺席或未解析就暂停 | 身份合并、真实人群、完整侧信息及实际泄漏。人数不能单独证明匿名性 |
| R18-2 | [按同观察类寻找共同支撑](Observations.md)。机证策略存在条件、受限直读及同一策略的见证重放 | 合法可达世界、实际读取端口、图的完整性及凭证可取得性。不同世界可各有依据，却无法只靠当前观察选出依据 |
| R18-3 | [实际扫描次数与新增激活](Increment18.md)。相容追加下按旧缺件逐行筛选与前后全表对照精确一致。任意固定缺证阈值都有误删反例 | 相容追加、规则和权限不变。存活不代表已解锁，也不保证前提可共同满足 |
| R18-3 | [单记录单方案的输出下界及达到界的枚举](Triangle18.md)。n 组需要至少 3ⁿ 条记录，逐点展开至少 n·3ⁿ 个顶点单元 | 符号存储、单路办理和真实调度各有不同成本。二元互斥不足以核总容量 |
| R18-4 | [同一说话人的有限确认协议](Pragmatic18.md)。强入口同时核对实例、主体、说话人、键、轮次、授权、有效时段和撤回。早期入口跨主体借证成功的反例保留 | 语用标签准确、签名可信、消息前缀齐全和服务端状态有效。派发不代表业务受理 |
| R18-5 | [版本候选、事实条件与未签入来源隔离](RoutingAndCost.md)。已知例外或例外未核均暂停 | 规则正文与签名绑定、适用范围、事实来源、有效期、同级冲突及例外优先级不能由时钟路由独立产生 |
| R18-5 | [联合边际分账和割目标归约](RoutingAndCost.md)。固定合取可作最大权闭合。任意多行非负固定合取相加也不能一般表示一次性替代收益 | 覆盖兑现、工作分解无重叠、基线完整、费用口径和回退轨迹。未宣称一般求解速度或实测降耗 |

## 反审如何改变了结论

1. [身份与探针](review-ports.md)发现请求只列允许键仍可暗读其他字段。新增 `Port18.direct` 按获准键取值，`hidden` 证明固定配置下未授权字段改变不影响观察。`actual` 重放政策实际选的编号，消除把另一条离线合法路径误交为执行记录的风险。
2. [组合与补证](review-plans.md)复核了边编号和实际枚举成本。三组三角形再加容量二，原来的 27 条极大集全部越界，却仍有另外 27 个极大二元方案。只过滤原来的极大集会漏光。组合约束变化须重新计算可行性。
3. [语用初审](review-dialog.md)针对旧 `send` 给出跨主体借权。保留该定义及 `borrowed`，正式的限定结论采用新 `gated`。对需要按时点重放的输入，`Settlement18.dispatch` 先按可见时间取前缀，`future` 证明更晚追加的记录不改变本次派发，`dispatchGuard` 把授权约束带回可见事件。早于撤回已经在途的消息仍可能到达。
4. [费用审查](review-cost.md)发现存在结算表仍可查询没执行过的计划。增加 `Settlement18.audit` 绑定实际尝试序列和范围，失败也付费，只有核准覆盖才抵扣。[固定合取审查](review-fixed.md)分别核验饱和割、最优割和误套 OR 的两种错误方向。
5. [加强入口再审](review-limits.md)保留未解决的实物前提。可用性信号可能泄漏，漏报撤回会误放行，同票号替换工作内容也会反转净额。即便数学条件均通过，也不能单凭本批推出实际业务结论、实物来源真实或节省资源。

## 证明与对照清单

| 模块 | 项数 | 直接接续 |
|---|---:|---|
| [Identity18](../../trajectory_verification/r18/Identity18.lean) | 6 | Privacy16 的过滤与联合观察 |
| [Witness18](../../trajectory_verification/r18/Witness18.lean) | 7 | Frontier17 的逐轮防卫、见证及重放 |
| [Port18](../../trajectory_verification/r18/Port18.lean) | 5 | Witness18 的观察策略与 Frontier17 的编号核验 |
| [Triangle18](../../trajectory_verification/r18/Triangle18.lean) | 18 | 三角图的表示、双射与输出下界 |
| [Increment18](../../trajectory_verification/r18/Increment18.lean) | 17 | Frontier17 的带符号前提与活性、防卫关系 |
| [Pragmatic18](../../trajectory_verification/r18/Pragmatic18.lean) | 17 | Protocol11 的同键派发与授权门 |
| [Admission18](../../trajectory_verification/r18/Admission18.lean) | 5 | Route9 的会话时钟与版本候选 |
| [Shared18](../../trajectory_verification/r18/Shared18.lean) | 7 | 独立工作行的替代覆盖与边际 |
| [Fixed18](../../trajectory_verification/r18/Fixed18.lean) | 10 | 固定合取割等式、最优解投影与析取限制 |
| [Settlement18](../../trajectory_verification/r18/Settlement18.lean) | 7 | Shared18 的工作并集、Pragmatic18 的授权及可见前缀 |

[独立脚本](adverse.py)以有限枚举检查[合成对照](output.txt)。小图 4,681 个子集逐项检查，十组用三色积生成后独立检查冲突与不可扩展。两个布尔事实和两个支撑共有 256 种真值表。观察零位、固定一位、两位时，分别有 31、49、81 张表允许至少一种有效的确定性选择策略。这里计数的是表，同一张表即使有多个可行策略也只算一次。另核 1,728 组有序尝试，以及 20,736 个割，其中也包括切断前提边的情形。没有用这些次数估计实际分布。

六份独立反审中的 Lean 片段在最终模块上分别本地重放。记录文件、片段序号、源码摘要、退出码和诊断字节数，见[本地记录](review-check.txt)。这些例子单列，不计入新增公开命名项或 CI 成功结论。

## 机器回执

[代码清单](code.sha256)覆盖核验提交的 13 件文件。旧门禁脚本与证明源码未改，工作流仅追加 [r18.sh](../../trajectory_verification/r18.sh)。旧 1677 项的输出是合并输出的逐字节前缀，[新增 99 项](additional-axioms.txt)含反例，合计 1776 个唯一声明。合并 SHA256 为 `8a20b6e8bd35af7ff820f70e7ce258b84cb2fdc1d1da0588641aae91a5a1c474`。检查每项公理依赖限于 `propext`、`Quot.sound`、`Classical.choice` 的子集。[本地内核输出](local-fresh.log)仅标示重放入口，命令退出码 0。合并导入重放不代表所有外部前提在同一真实业务上都成立。

[CI 52931036880 / job 163873648364](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52931036880/job/163873648364) 的 [11 个步骤全部通过](52931036880/job.json)。回读的原始 job 日志为 303292 字节，SHA256 为 747903027e178a1722c8d94b0c58d02fe44e3f501a5df7a8a110a643e36e902d。保留逐行原始时间戳和换行，不转发运行器环境与无关路径。[截取清单](52931036880/segments.json)使用原始日志从 1 开始的闭区间行号。

| 原始记录 | 行号 |
|---|---|
| [冻结 A 的三段输出和内核回执](52931036880/lean.log) | 222–2542、2547–2548 |
| [G20 合并输出和内核回执](52931036880/g20.log) | 2564–2724 |
| [R3/R4、71 条依赖和 Review34 重放](52931036880/r34.log) | 2745–2827 |
| [R7/R8、94 条依赖及 Review78 重放](52931036880/r78.log) | 2852–2959 |
| [R9–R17、200 条依赖及 Review917 重放](52931036880/r917.log) | 2989–3205 |
| [R18 新增 99 条依赖及 ReviewR18 重放](52931036880/r18.log) | 3234–3346 |
| [运行器的 checkout 兼容性提示](52931036880/runner.log) | 3358 |

原日志中有一条 checkout 的 Node.js 运行时弃用提示，出现在证明重放之后。六个证明段均未见编译错误、警告或 sorryAx。远端作业验证的是上述代码提交，随后仅增加此证据目录。

## 复核方法

在证据目录中核对并重放独立对照。可把完整原始 job 日志的路径作为 `verify.py` 的唯一参数核对原始字节和行号。旧证据目录中若有原工作流的冻结摘要，须在对应历史提交核验。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -IB verify.py
python3 -IB adverse.py | cmp - output.txt
cat ../../trajectory_controlled/rectified/local-axioms.txt ../g20/additional-axioms.txt ../r34/additional-axioms.txt ../r78/additional-axioms.txt ../r917/additional-axioms.txt additional-axioms.txt | sha256sum
~~~

在本次代码或归档提交的干净仓库根目录执行。需既有固定 Lean 4.30.0、leanchecker 和原八条源码，按[工作流](../../../.github/workflows/trajectory-proof.yml)的版本设置 `LEAN_BIN` 与 `LCA`，各入口共用同一次构建目录。最后一段单独回放反审。

~~~bash
set -euo pipefail
log=$(mktemp)
bash research/trajectory_verification/frozen-a.sh | tee "$log"
test "$(grep -c '^Build directory ' "$log")" = 1
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
for gate in joined r34 r78 r917 r18
do
  bash "research/trajectory_verification/$gate.sh" "$dir"
done
for note in research/trajectory_evidence/r18/review-*.md
do
  sed -n '/^```lean$/,/^```$/p' "$note" | sed '1d;$d' | LEAN_PATH="$dir" "$LEAN_BIN" -j2 --stdin
done
~~~
