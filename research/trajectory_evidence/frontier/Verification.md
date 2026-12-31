# 复验记录

固定[基准 0fbbe7d](https://github.com/laubeing-droid/legal-capability-distillation/commit/0fbbe7dd067763dc2b5f465499a629797bdfbc3d)和[本批源码 088a368](https://github.com/laubeing-droid/legal-capability-distillation/commit/088a36896765f2552533caac8cf1d0c57af9f603)。[11 件代码](code.sha256)为八个模块、模块清单、[编译核验脚本](../../trajectory_verification/frontier.sh)及原[工作流](../../../.github/workflows/trajectory-proof.yml)。只增加一项后续检查。沿用[既有公开参考](../continuation/Sources.md)、[交接六件](input.sha256)与[数学原件八件](math.sha256)。来源摘要与 Lean 导入是两类记录。

## 先验归档

在含本归档的干净提交根目录执行。Python 3.10 及以上，使用标准库并保留断言。下列检查不联网。

~~~bash
set -euo pipefail
e=research/trajectory_evidence/frontier
(cd "$e" && sha256sum -c SHA256SUMS)
python3 -IB "$e/verify.py"
python3 -IB "$e/catalog.py" | cmp - "$e/PROOFS.md"
python3 -IB "$e/check_scan.py" | sha256sum
~~~

[核验脚本](verify.py)从旧原件和[本批新增段](additional-axioms.txt)拼回完整依赖输出，逐段查摘要、具名声明顺序与唯一性、标准公理、远端提交、作业编号及重放标记。若持有 [job 164021590414](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52975490739/job/164021590414) 的原始日志，可用[行号区间](52975490739/segments.json)核实际截取字节。后两项可依次省略，分别指含嵌套摘要的交接目录和按清单文件名平放的数学源码目录。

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
for gate in joined r34 r78 r917 r18 r1921 continuation fields scope chronicle sharedrun frontier
do
  bash "research/trajectory_verification/$gate.sh" "$dir"
done
python3 -IB "$e/replay_reviews.py" "$dir"
python3 -IB "$e/compare.py" "$dir" | cmp - "$e/compare.txt"
(cd "$dir" && LEAN_PATH="$dir" "$LEAN_BIN" -j2 --stdin) < "$e/batch.lean" | cmp - "$e/batch.csv"
~~~

[首轮本地重放](local-fresh.log)在原冻结依赖上重新编译本批，第二次在单独目录使用仓内脚本重新生成同一输出，[末四行](local-gate.log)含增量检查与新内核重放标记。远端由冻结源码开始。新模块逐一拒绝编译诊断，具名声明只许标准 `propext`、`Quot.sound`、`Classical.choice` 的子集。计数不含匿名例、私有引理与求值。

## 三种独立核对

1. [四个匿名例](review-check.txt)分属[订单顺序](review-scan.md)与[报价和续查](review-meter.md)两个代码块。每行记录文件名、块号、原代码 SHA256、编译退出码与诊断字节数。[本地脚本](replay_reviews.py)按块另启编译器。
2. [Python](check_scan.py)分别执行原扫描和递增扫描，[对照脚本](compare.py)再让 Lean 按原定义计算。逐项检查输出字段与字节。[结果摘要](compare.txt)中每条汇总依次为输入数、旧新位置数、旧新总费、节省数、增费数和持平数。首轮临时目录只含增量模块，缺失旧 `BatchCases` 导入，加载时退出。改用完整冻结依赖与独立重编目录后通过。
3. [同案求值](batch.lean)在原例、保管费上调、业务限额下调、缺尾、猜测水位及越界账单上执行旧无绑定、旧绑定与新绑定入口。还断言两种计量调度与绑定入口返回的完整有序事件一致。[原始输出](batch.csv)只展示通过位、申报水位与指定报价。异常输入仍沿用固定预留。最后一行篡改首个账单序号，和独立反审中篡改末行的反例分开。

文档匿名例、有限求值与生成 C 的核对均为本地交叉检查。远端 CI 重放具名声明和导入依赖。核验通过不认证外部见证、合同价格的充分性或设备性能。

## 编译器输出与空间口径

[单遍核对记录](OneVisit.md)列出旧、新前向分支及其 C 摘要。相同 Linux x86_64 环境下，在上述完整编译目录运行

~~~bash
(cd "$dir" && LEAN_PATH="$dir" "$LEAN_BIN" -j2 -c /dev/stdout CutScan.lean) | sha256sum
~~~

输出 30,370 字节，SHA256 为 `0c7d37ef9a67a99f7b71f3d8dcead62435ed264665968041f4aae026dc78996e`。第 101 和 339 行分别是 `probe` 与行扫描的回跳。该观察仅涉及指定编译器输出，未测机器指令、内存峰值或业务吞吐。
