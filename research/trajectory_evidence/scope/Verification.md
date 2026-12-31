# 复核入口与失败边界

## 输入

[上一批公开来源](../continuation/Sources.md) 中的 40 §1 和 42 §4.2(1) 连接逐拍读写、报警与残态，41 §2 连接可观察信息和合法选择。沿用同一份 [6 件交接清单](input.sha256) 和 [8 件公开数学参考清单](math.sha256)。原仓的条件信息、风险和后果评价用于对照适用条件，不假定与本仓定义形式等价。形式依赖由 Lean 各模块的 `import` 确定。对照原 2,007 项和本批 [88 条源码](PROOFS.md) 可逐个定位。

编译要求固定的 Lean 4.30.0 与同版 leanchecker、[原工作流](../../../.github/workflows/trajectory-proof.yml)指定的 [DistillationBound.lean](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean) 及 Python 3.10 以上的标准库。原件 SHA256 为 `8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1`。`LCA` 指向已有原件仓库，`LEAN_BIN` 指向该版本编译器。从本证据提交的仓库根目录运行。

~~~bash
set -euo pipefail
e=research/trajectory_evidence/scope
(cd "$e" && sha256sum -c SHA256SUMS)
python3 -IB "$e/verify.py"
python3 -IB "$e/catalog.py" | cmp - "$e/PROOFS.md"
python3 -IB "$e/check_choice.py" | cmp - "$e/check_choice.txt"
~~~

上述检查不执行 Lean。若另有 [job 163948596089](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52953490905/job/163948596089) 原日志，可对 [segments.json](52953490905/segments.json) 的每段逐行比对。可选的第二、三参数为六件交接文件所在目录和八份公开数学源码按文件名平放的目录。

~~~bash
python3 -IB "$e/verify.py" "$RAW_JOB_LOG" "$HANDOFF_DIR" "$MATH_FILES_DIR"
~~~

## 从源码重放

~~~bash
log=$(mktemp)
bash research/trajectory_verification/frozen-a.sh | tee "$log"
test "$(grep -c '^Build directory ' "$log")" = 1
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
for gate in joined r34 r78 r917 r18 r1921 continuation fields scope
do
  bash "research/trajectory_verification/$gate.sh" "$dir"
done
python3 -IB "$e/replay_reviews.py" "$dir"
~~~

每轮完整复算使用新目录。本地对上批已冻结的依赖重用其编译物，在空白增量目录重编本批所有模块，核对 [scope.sh](../../trajectory_verification/scope.sh) 的完整声明前缀、顺序和公理白名单，另用 [新内核](local-fresh.log) 重放全部导入图。远端从固定源重新编译。只允许标准依赖 `propext`、`Quot.sound`、`Classical.choice` 的子集。远端只负责命名证明和全图重放。六个文档块由本地六个独立编译器进程重放，摘要、退出码和诊断字节数见 [review-check.txt](review-check.txt)。Python 对照自行枚举，另有两条 Lean 例核对同一表上的代表性输出。

## 发现和处理

| 先前不足或实际失败 | 修订和保留范围 |
|---|---|
| 同一写入在不同时间均可被完整解码，报警时点却不同 | [ClockCells](ClockCells.md) 验水位和活动日期。单步失配可以定位。通过只说明指定报告和前缀相符 |
| 写入键获准但影响监视器，同一结论下休眠分支可留下不同余项 | [CellIsolation](CellIsolation.md) 逐拍重走实际读集。重用前缀后必须从残态复验后缀。初审核读版本与终版只差末尾一个空行，两个摘要均留在[反审](review-isolation.md)，终版重放同段 |
| 相同编号被两份命令目录重释，或解码成功但实际帧被时钟丢弃 | [FrozenOrders](FrozenOrders.md) 冻结清单，另作解码全域差异检查。由实际选路再核推进。未认证外部身份 |
| 原策略先取赢家再筛，最优项失去交付资格时其他合法方案已丢失 | [ScopeCases.postFilter](../../trajectory_verification/scope/ScopeCases.lean) 保留反例。改为先核所有约束，再取全部同价最优者 |
| 初版上界用任意编号初始化，未登记 42 或不合格 0 会污染数值 | [原攻击](review-value.md) 和 [SeedGuard](SeedGuard.md) 均保留。新入口绑定实际合格零问赢家作初值，证出每个非空观察类的共同合格动作 |
| 初稿的截断证明未拆开两个投影，时刻表前缀映射的改写方向有误，两个模块的同名声明产生歧义 | 分别化简两投影，用列表映射到前缀的正确方向，显式指定命名空间。初稿诊断不作验收。本地两份合并输出逐字节相同，公开代码的 14 个路径均按远端 Git 对象再次核对 |

验收只针对指定有限输入和假设。证明本身不能核实自然数时间对应哪次现实操作、原始数据的取得权、反事实收益、实际授权变化、未知世界、工具返回的真伪或性能收益。
