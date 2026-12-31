# 复验记录

固定[基准 8c69ec5](https://github.com/laubeing-droid/legal-capability-distillation/commit/8c69ec5c5fed014c9440d63574668f73ac452f55)和[本批源码 f5b6802](https://github.com/laubeing-droid/legal-capability-distillation/commit/f5b68026e189d8f1cb0f800011f1a04537f20fe9)。[14 件代码](code.sha256)为十一个模块、模块清单、[编译核验脚本](../../trajectory_verification/slotindex.sh)及原[工作流](../../../.github/workflows/trajectory-proof.yml)。只增加一项后续检查。沿用[既有公开参考](../continuation/Sources.md)、[交接六件](input.sha256)与[数学原件八件](math.sha256)。来源摘要与 Lean 导入是两类记录。

## 先核归档

在含本归档的干净提交根目录执行。Python 3.10 及以上，使用标准库并保留断言。下列检查不联网。

~~~bash
set -euo pipefail
e=research/trajectory_evidence/slotindex
(cd "$e" && sha256sum -c SHA256SUMS)
python3 -IB "$e/verify.py"
python3 -IB "$e/catalog.py" | cmp - "$e/PROOFS.md"
python3 -IB "$e/check_join.py" | sha256sum
~~~

[核验脚本](verify.py)从旧原件和[本批新增段](additional-axioms.txt)拼回完整依赖输出，逐段查摘要、具名声明顺序与唯一性、标准公理、远端提交、作业编号及重放标记。若持有 [job 164049312036](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52983838722/job/164049312036) 的原始日志，可用[行号区间](52983838722/segments.json)核实际截取字节。后两项可依次省略，分别指含嵌套摘要的交接目录和按清单文件名平放的数学源码目录。

~~~bash
python3 -IB "$e/verify.py" "$RAW_JOB_LOG" "$HANDOFF_DIR" "$MATH_FILES_DIR"
~~~

## 再由源码重放

沿用 Lean 4.30.0、同版 leanchecker 和原 [DistillationBound.lean](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)。原摘要为 `8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1`。`LEAN_BIN` 指向编译器绝对路径，`LCA` 指向含上述文件的仓库根。继续在同一 shell 中执行。

~~~bash
log=$(mktemp)
bash research/trajectory_verification/frozen-a.sh | tee "$log"
test "$(grep -c '^Build directory ' "$log")" = 1
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
for gate in joined r34 r78 r917 r18 r1921 continuation fields scope chronicle sharedrun frontier slotindex
do
  bash "research/trajectory_verification/$gate.sh" "$dir"
done
python3 -IB "$e/replay_reviews.py" "$dir"
python3 -IB "$e/compare.py" "$dir" | cmp - "$e/compare.txt"
(cd "$dir" && LEAN_PATH="$dir" "$LEAN_BIN" -j2 --stdin) < "$e/batch.lean" | cmp - "$e/batch.csv"
~~~

[首轮本地重放](local-fresh.log)在原冻结依赖上重新编译本批，第二次在单独目录使用仓内脚本重新生成同一输出，[末四行](local-gate.log)含增量检查与新内核重放标记。远端由冻结源码开始。新模块逐一拒绝编译诊断，具名声明只许标准 `propext`、`Quot.sound`、`Classical.choice` 的子集。计数不含匿名例、私有引理与求值。

## 三种独立核对

1. [六个匿名例](review-check.txt)分属[合并和下游核验](review-join.md)与[费率及中途撤权](review-rate.md)两段。逐块保存 SHA256、编译退出码和诊断字节数。[匿名例重放](replay_reviews.py)为每段单独启动编译器。
2. [独立 Python 程序](check_join.py)以两两比对、顺序去重和排序实现原法，以槽表另算候选，用集合条件再核一次。[对照脚本](compare.py)调用实际 Lean 旧、新及计费合并定义，先逐项比较完整返回值，再用一一对应的事件编号输出结果。两边 11,285 行、每行五列的 CSV 逐字节相同。[结果摘要](compare.txt)保留查询及 CSV 摘要，原数据可由程序直接重建。
3. [整包求值](batch.lean)保持原算例组 0 行 3 和独立水位 8。从两个业务入口直接比较完整事件列或拒绝，另以登记行复算计费分项并逐行检查加总。[原始输出](batch.csv)中的 T 是终点，L 是发送核验位置。unresolved 表示封签或行没有解析成功，未收合并及授权价。授权后拒绝的样本仍按指定费率保留共同预留。核验脚本另用 Python 按已记录的退出点复算 20 行授权分项，并从原副本的序号、原计费约定和每行方案重算 10 行通过项的总价。这里没有用 Python 独立证明每个退出点的真实性。

具名声明及其依赖由独立 CI 重放。匿名例、两种有限对照与生成 C 的检查在云端本地完成，不计进 CI 声明数。源码草稿曾遇到保留字命名和不可用的拆分策略，分别改用 collect 和现有逻辑策略。草稿未计为通过。

## 编译产物的核对范围

同一 Linux x86_64 环境、Lean 4.30.0，在上述编译目录运行

~~~bash
(cd "$dir"; export LEAN_PATH="$PWD"
for m in WorkUnion EventOrder TaskBridge WeaveRead SeriesChoice PulseCost TimedLog LiveOnce SlotTable SlotOrder
do
  "$LEAN_BIN" -j2 -c /dev/stdout "$m.lean" | sha256sum
done)
~~~

前八个模块的摘要同[有序对](PairBill.md)、[首见查找](FirstBill.md)及[授权检查](LiveOnce.md)记录一致。另两件如下。

| 模块 | 字节 | SHA256 | 核对位置 |
|---|---:|---|---|
| SlotTable | 10,236 | 302e2d761fe25975a295a7ce58c0060a00e120147d0525400e88f69101b5b975 | 第 47、65 行取槽与写槽，150、164 行交给 put 然后回跳 |
| SlotOrder | 6,421 | 9fb17bd797a3d18b5c0d9249cd089aad438f12b0d302d70e63b71d6cf751fdc3 | 第 136 行比较长度，151 行才开表，152、164 行依次填两表，175 行收集 |

该编译器的 include/lean/lean.h 第 935–950 行检查数组是否独占，必要时复制。核对 C 调用点不包含编译器正确性证明、数组始终独占的证明、外部见证真伪或物理成本测量。
