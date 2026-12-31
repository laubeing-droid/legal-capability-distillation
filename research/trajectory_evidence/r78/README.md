# R7 / R8　同案接替的数学核验

**不采纳原稿的无条件资源判据。** 只有昂贵案件回退时，原式可把均费从 5 升到 5.5 的方案判成节省。只有便宜案件回退时，也可错拒均费从 5 降到 3.5 的方案。应对每一维计入实际触发案件的追加费用。独立核对凭证、权限、父证据与业务正确性仍然必要。

[冻结原件及协调审查](https://github.com/laubeing-droid/legal-capability-distillation/tree/8e8b5be83d3879926410a1917e366605104a9359/research/transfer_unified/purpose-theory/r7-r8-handoff) · [联络板](https://github.com/laubeing-droid/legal-capability-distillation/issues/1#issuecomment-8247012922) · [核验代码 0c81df9](https://github.com/laubeing-droid/legal-capability-distillation/commit/0c81df9ce048125cb9a2bf502031144752237706) · [原 1383 项](../r34/README.md)

[四件输入摘要](input.sha256)与冻结提交逐件核对。原清单 SHA256 为 `a50a56393255a33367a0277c329c32a49e5a8be48a895c25e86e279aed1110b6`。联络板指定回帖正文加末尾换行的 UTF-8 摘要为 `cf5e1b9be37ba2e72bf803e81e8f40d82c91fc88de27506861326b021c0f8dc1`。两份公开脱敏候选均保持原样，仅在此给出核验和修正。没有访问封存的私例，也没有把其他版本当作本次输入。

## 原始陈述与核验结论

| 编号 | 待核主张 | 结论及证据 |
|---|---|---|
| R7-1 | 域内区分与零损替代，平衡划分是对数步数的充要条件 | [有限支撑上的代表选择成立](R7.md)。仅真项在库且应答同域可信。平衡划分加进展足够，必要性被 2ᵏ 族反驳 |
| R7-2 | 计入误报缺失后给出正完成率及摊销保证 | [阈值任务给出有解失败数上界](R8.md)。须检查分母、边际以及实际回退代价。一般分布尾界未验 |
| R7-3 | 枚举及哈希式已给出无遗漏精确复杂度 | [机证实际枚举量和条件费用](R7.md)。逐行两个可选路由仍可拟合任意二元标签。固定桶大小也不能限制任意求逆工作量 |
| R7-4 | 累计撤权与按槽计费 | [任意有限派发序列的累计门禁成立](Repair78.md)。重入会击穿按槽一次计费，改为按访问和触发累计 |
| R7-5 | 辅助观察无用的必要条件及代理收缩 | [核准耦合下逐点保真](Proxy78.md)。独立乘积是充分条件。合成均费 21 依赖费用与联合支撑，增加 79 单位开销即打平 |
| R8-1 | 标量共形区间必错判异常族或全部拒答 | [限定两残差及严格尺度比时成立](R8.md)。尺度达到两倍时已有例外，不能推广到任意包装器 |
| R8-2 | 按流水号消重，阈值开区间分叉，修复费线性 | [驳回裸编号和左开端点](Receipt78.md)。同号跨发行方可独立，异号可同笔，100 也分叉。[修复预算](Repair78.md)须计重入、失败、重验及后段重建 |
| R8-3 | 最大主路比值加回退率小于一等价于三维下降；实机提速 | [原式两个方向均有反例](R8.md)。给出修正等价条件和原式适用的均价条件。微窗口少计 45 个历史位置，时延仅为模型估计 |

旧 [R1/R2 反例](../g20/purpose/README.md)及 [R3/R4 的逆像、一般询问界、局部包络和整树调度](../r34/REVIEW.md)继续有效。本轮未把这些旧结果重新列为新增。合成值及分布用于区分命题，没有用模型、客户数据或机器测量构造通过结论。

## 如何读联合命题

[Joint78.reviewed](../../trajectory_verification/r78/Joint78.lean#L94) 对同一有限表使用凭证计算的区间做阈值判定，独立参照用于审查，实际回调记录同时进入分账和费用比较。它保证在明确参照条件下，主路答出的标签与参照一致，提供完成数量的下界，并把同一批账单的严格比较与固定成本摊销连接。即使没有主路作答，单独的条件保真仍可能空真，须同时看完成数。没有据此推导真实教师能力、全部案件可达、授权来源可靠或真实硬件降耗。

代理、查询、作用域和重放结论分别针对各自给定的数学对象。要应用于同一实际任务，还要独立核验合法候选与查询、上游材料和事件范围、同一版本的耦合与权限、回退及失败账目、参考目标和审批。`Joint78.injectedCache` 驳回了仅凭标签信任任意缓存，`Joint78.costsAlone` 展示了低费用同时伴随全缺件妄断。没有把系统接入生产。

## 可定位的证明和回执

| 新增源码 | 项数 | 实质 |
|---|---:|---|
| [Domain78](../../trajectory_verification/r78/Domain78.lean) | 6 | 域、最小代表、条件步数及不平衡族 |
| [Width78](../../trajectory_verification/r78/Width78.lean) | 8 | 枚举、标签泄露、核算及长逆像反例 |
| [Bill78](../../trajectory_verification/r78/Bill78.lean) | 9 | 触发增量、三维正差、摊销、正反误判 |
| [Ledger78](../../trajectory_verification/r78/Ledger78.lean) | 8 | 前缀与增量配对、核算及短任务反例 |
| [Cal78](../../trajectory_verification/r78/Cal78.lean) | 6 | 排序、秩、尺度与中心限制 |
| [Proxy78](../../trajectory_verification/r78/Proxy78.lean) | 14 | 区间收缩、条件独立、消去辅助观察与增益 |
| [Receipt78](../../trajectory_verification/r78/Receipt78.lean) | 13 | 归并、净流、两端见证及分叉 |
| [Repair78](../../trajectory_verification/r78/Repair78.lean) | 17 | 累计禁集、后缀重建、逐次预算与几何和 |
| [Score78](../../trajectory_verification/r78/Score78.lean) | 6 | 自主完成、假缺失、错误、补救及费用上限 |
| [Joint78](../../trajectory_verification/r78/Joint78.lean) | 7 | 同一输入的核验、账目、反例与原式数字校核 |

[新增 94 个声明的公理依赖](additional-axioms.txt)共 6236 字节，含驳回原命题的反例。原 1383 项的 105627 字节输出为完整前缀。合并输出 111863 字节，1477 个唯一名称，SHA256 为 `441afa53c2dd0d3254eeefc860bc648a9d9ec345432638fa8dd62ca4d3c9a359`。公理白名单为 propext、Quot.sound、Classical.choice。公开定理计数不包含定义与私有引理。名称和依赖表、编译诊断和新内核重放分别核查。

[原候选工作流](../../../.github/workflows/trajectory-proof.yml)保留同一分支、路径、只读权限、固定 Lean 4.30.0 和原八条的固定来源与摘要。末尾新增 [R7/R8 检查](../../trajectory_verification/r78.sh)，锁定旧脚本和清单，先后核对全部输入、禁用语法、无诊断编译、逐项审计、导入图。核验提交的 13 件变更见 [code.sha256](code.sha256)。

[CI 52922551856 / job 163845909842](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52922551856/job/163845909842) 的 [9 个步骤全部通过](52922551856/job.json)。回读的原始 job 日志为 268560 字节，SHA256 为 139aef73bcc85a7f98b0b1436aa5a48fb7026f26f2107c030176c9433611f0df。保留逐行原始时间戳和换行，不转发运行器环境与无关路径。[截取清单](52922551856/segments.json)使用原始日志从 1 开始的闭区间行号。

| 原始记录 | 行号 |
|---|---|
| [冻结 A 的三段输出和内核回执](52922551856/lean.log) | 222–2542、2547–2548 |
| [G20 合并输出和内核回执](52922551856/g20.log) | 2564–2724 |
| [R3/R4、71 条依赖和 Review34 重放](52922551856/r34.log) | 2745–2827 |
| [R7/R8、94 条依赖及 Review78 重放](52922551856/r78.log) | 2852–2959 |
| [运行器的 checkout 兼容性提示](52922551856/runner.log) | 2971 |

原日志中有一条 checkout 的 Node.js 运行时弃用提示，出现在证明重放之后。四个证明段均未见编译错误、警告或 sorryAx。远端作业验证的是上述代码提交，随后仅增加此证据目录。

## 复核入口

在本目录离线核对。若持有原始未改写 job 日志，可再将日志路径作为 `verify.py` 的唯一参数，核查保留段与原始字节。若持有冻结公开原件，可在其目录对本页的 `input.sha256` 使用 `sha256sum -c`。独立脚本按合法合成范围用有理数、枚举和逐位置相加，校核结果列于 [output.txt](output.txt)，不执行模型或替代内核检查。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -IB verify.py
python3 -IB adverse.py | cmp - output.txt
cat ../../trajectory_controlled/rectified/local-axioms.txt ../g20/additional-axioms.txt ../r34/additional-axioms.txt additional-axioms.txt | sha256sum
~~~

从干净仓库根目录按同一提交的源码复核。需要已具备固定 Lean 4.30.0、leanchecker 及原八条证明源码。设置 `LEAN_BIN` 为 lean 文件、`LCA` 为对应原八条的源码根。核验提交和只增加归档的后继提交都可使用。四个入口顺序共用本次构建目录。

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
~~~
