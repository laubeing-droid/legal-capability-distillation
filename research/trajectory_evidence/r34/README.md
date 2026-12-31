# R3 / R4　从可验回执识别既有计算

**结论有三个限制。** 第一，真实功能确在候选库、许可查询能区分且回执可信，才有识别保证。第二，局部数值证书对覆盖的输入成立，不能据此免查许可、证据和案件事实。第三，整棵子树的最优查询顺序依赖结果和费用的联合分布。放宽任一条件都有反例。此次没有完成真实教师能力替代，也没有证明法律任务的实际资源下降。

[公开接力命题](https://github.com/laubeing-droid/legal-capability-distillation/issues/1#issuecomment-8246711946) · [核验提交 41268ad](https://github.com/laubeing-droid/legal-capability-distillation/commit/41268adf9343fd9dbd1d59ec0b38d4b2505874bc) · [审查与反例](REVIEW.md) · [新增声明原始输出](additional-axioms.txt) · [原 1312 项及前轮驳回](../g20/README.md)

本轮仅采用上述公开符号与合成输入。接力正文 UTF-8 加行末换行的 SHA256 为 `a15b4061a37ca827b36627b04feb674d533997e451dffba4e87cbd17c476fa43`。原稿、案件和第三方工具源码没有入库。以下给出研究命题的精确化、机证与独立反查。

## 实际能推出什么

- **同值不等于同一计算。** 源月有 31 天，目标月有 28 天，目标日 28 有四个原像。非闰年对一月的 15 日观察一次，无法分辨直移两月和分两次各移一月。若法律和工具权限允许区分性询问，31 日给出 31 与 28 两个结果。这里只映射了 [JC 归档中一个真实日号端口](REVIEW.md)，未执行宿主。
- **区分算式需要明确单位和区分点。** 两种算式在 (100,25,3,3) 都得 39，末项改为 7 得到 37 与 35。受检连接使用五倍整数刻度，对应 185 与 175。给错单位的测试回执 37 会挂起。例子表示计算差异，无法裁定哪种处理适用某案。
- **识别有精确的询问边界。** 对 H 个在合法域两两可分的候选，逐轮消歧至多问 H−1 次。整数阈值族 H=32 时，最坏自适应询问 5 次，固定询问至少 31 次。只允许问“是否恰好为此项”的族仍有可达路径要问 31 次。逐桶锚点比较另计 nb 次，不能从询问数推算总费用。
- **保守拒签可以通过等价改写解除。** 初始槽 [D,M,0]。同样三个节点，5D−min(M,5D) 和 max(0,5D−M) 在全部整数输入上相同。M=100、10≤D≤15 时，原图独立传播得到 [−25,25]，改写图得到 [0,0]。在逐槽检查一个输入见证后，证明覆盖盒内每个 D，且对应原图。没有减少图节点。无可行输入时不能凭单点放行。
- **取证顺序的结论有边界。** 三叶例先查第一项或第二项，最小期望分别为 7.4 和 8 个指定单位。四叶例允许中途换树时已有 104/16 优于八种整树顺序最低 106/16 的机证。另一条先查 B 的路径给出 100/16，属于[独立有理数复算](output.txt)。若结果独立而费用依赖另一结果，按边际比值排序甚至会从 4 升至 4.5。

## 机证目录

| 源码 | 条数 | 核验内容 |
|---|---:|---|
| [Inverse34](../../trajectory_verification/r34/Inverse34.lean) | 12 | 逆像充要、切口归纳、连接、日号、严格行计数和数值界 |
| [Probe34](../../trajectory_verification/r34/Probe34.lean) | 17 | [探针、阈值最坏可达分支、固定表与不平衡下界](Probe34.md) |
| [Envelope34](../../trajectory_verification/r34/Envelope34.lean) | 13 | [共享图局部声性、条件精确性、恒定性归约和相关性反例](Envelope34.md) |
| [Schedule34](../../trajectory_verification/r34/Schedule34.lean) | 6 | [交换、固定分布下的整树策略、三叶与交错反例](Schedule34.md) |
| [Identify34](../../trajectory_verification/r34/Identify34.lean) | 5 | 合法接线、全桶碰撞、完整筛选与受限询问 |
| [Scale34](../../trajectory_verification/r34/Scale34.lean) | 8 | 单位、算式区分、两图同值、局部证书到原图 |
| [Forms34](../../trajectory_verification/r34/Forms34.lean) | 3 | 结构化算式与上述筛选的组合、区分条件、缺件拒选 |
| [Boundary34](../../trajectory_verification/r34/Boundary34.lean) | 7 | 空盒反例和见证修正、价格依赖、同率异判、库外反例 |

八模块新增 71 个公开定理，包含否定结果。它们没有改写原先的端到端定理。原 1312 个声明的 100438 字节审计输出完整保留为前缀，新段 5189 字节。合并 1383 个名称互异，105627 字节，SHA256 为 `73d25693800fa10796c924017d267f269dc37094ff2c3cba69104df06c287045`。公理依赖只允许 propext、Classical.choice、Quot.sound。计数用于定位审计范围。

## 证据及复核

[工作流](../../../.github/workflows/trajectory-proof.yml)在 A 独立候选原有两段重放后追加 [R3/R4 门禁](../../trajectory_verification/r34.sh)。[代码清单](code.sha256)覆盖核验提交的 11 件变更文件。[输入清单](../../trajectory_verification/r34/SHA256SUMS)覆盖八个 Lean 源文件。工作流以只读仓库权限运行，保留原八条证明的来源和固定摘要，先核旧构建脚本和文件树，再查新增语法、编译输出、名称次序、依赖清单和新内核导入图。

[CI 52918790866 / job 163833651013](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52918790866/job/163833651013) 的 [8 个步骤全部通过](52918790866/job.json)。回读的原始 job 日志为 257363 字节，SHA256 为 61922ed9c8bc7f695b1a0bbe7165b03e8f93c8db586c44873bce0f184f4f45a5。保留逐行原始时间戳和换行，不转发运行器环境与无关路径。[截取清单](52918790866/segments.json)使用原始日志从 1 开始的闭区间行号。

| 原始记录 | 行号 |
|---|---|
| [冻结 A 的三段输出和内核回执](52918790866/lean.log) | 221–2541、2546–2547 |
| [G20 合并输出和内核回执](52918790866/g20.log) | 2563–2723 |
| [新增编译、71 条依赖和 Review34 重放](52918790866/r34.log) | 2744–2826 |
| [运行器的 checkout 兼容性提示](52918790866/runner.log) | 2838 |

原日志中有一条 checkout 的 Node.js 运行时弃用提示，出现在证明重放之后。三个证明段均未见编译错误、警告或 sorryAx。远端作业验证的是上述代码提交，随后仅增加此证据目录。

本目录下离线复核。`verify.py` 对照源码名称、逐段摘要与远端保留回执，不执行模型或调用宿主。若手头已有该 job 的未改写完整日志，可将路径作为唯一参数再核四段原始字节。`crosscheck.py` 只使用标准库有理数和合成布尔赋值，独立核对有限例。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -IB verify.py
python3 -IB crosscheck.py | cmp - output.txt
cat ../../trajectory_controlled/rectified/local-axioms.txt ../g20/additional-axioms.txt additional-axioms.txt | sha256sum
~~~

在该核验提交或仅增加此证据目录的提交上，从干净仓库根目录重放证明。须已有工作流固定的 Lean 4.30.0（含 `leanchecker`）和原始八条证明，分别以 `LEAN_BIN` 指向 lean 文件、`LCA` 指向对应源码根。三个阶段共用本次新建的构建目录。

~~~bash
set -euo pipefail
log=$(mktemp)
bash research/trajectory_verification/frozen-a.sh | tee "$log"
test "$(grep -c '^Build directory ' "$log")" = 1
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
bash research/trajectory_verification/joined.sh "$dir"
bash research/trajectory_verification/r34.sh "$dir"
~~~
