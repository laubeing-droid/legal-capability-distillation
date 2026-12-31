# 从源码、原始日志和独立有限计算复核

## 冻结输入与口径

基准为[上批归档 61ccc86](https://github.com/laubeing-droid/legal-capability-distillation/commit/61ccc866613ebdcac563631a220c8f3b76b41ea6)。沿用[公开命题及对应来源](../continuation/Sources.md)中 40 §1、42 §4.2(1) 的残态、时序与访问，41 §2 的观察与选择，以及前批[实际交付条件](../scope/Decision.md)。[公开交接六件](input.sha256)和[公开数学源码八件](math.sha256)保留原摘要。对照文献与形式导入分开，未声称两个数学仓的定义已形式等价。

本轮代码为 [b3564be](https://github.com/laubeing-droid/legal-capability-distillation/commit/b3564bece4a6ca261b901c89cd1a4b022ed5407a)，[16 件源码清单](code.sha256)含 13 个模块、模块清单、增量脚本和工作流。原[工作流](../../../.github/workflows/trajectory-proof.yml)只追加本批重放，并将超时从 45 分钟调至 60 分钟。上批整个作业约 40 分钟，本批每轮还须重放此前的全部导入。运行器、读取权限和版本未改。

## 离线核对

从本证据提交的仓库根目录运行。使用 Python 3.10 以上标准库，保留断言。下列命令不会联网或调用 Lean。

~~~bash
set -euo pipefail
e=research/trajectory_evidence/chronicle
(cd "$e" && sha256sum -c SHA256SUMS)
python3 -IB "$e/verify.py"
python3 -IB "$e/catalog.py" | cmp - "$e/PROOFS.md"
python3 -IB "$e/check_paths.py" | cmp - "$e/check_paths.md"
~~~

`verify.py` 以此前各段的原件与[新段](additional-axioms.txt)逐段拼接，检查各期总摘要、具名声明的唯一性、次序、允许公理、重放标记和提交绑定。清单针对本次提交，应在干净检出中使用。若另持 [job 163974240807](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52961211993/job/163974240807) 未改写的原日志，可按[原行号](52961211993/segments.json)核每段字节。第一参数可单用，后两项依次为六件交接目录及八份源码按文件名平放的目录。

~~~bash
python3 -IB "$e/verify.py" "$RAW_JOB_LOG" "$HANDOFF_DIR" "$MATH_FILES_DIR"
~~~

## Lean 重放

需已有 Lean 4.30.0、同版 leanchecker 和原 [DistillationBound.lean](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)。`LEAN_BIN` 指向编译器绝对路径，`LCA` 指向含上述目录结构的仓库根。原件 SHA256 为 `8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1`。在同一 shell 继续。

~~~bash
log=$(mktemp)
bash research/trajectory_verification/frozen-a.sh | tee "$log"
test "$(grep -c '^Build directory ' "$log")" = 1
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
for gate in joined r34 r78 r917 r18 r1921 continuation fields scope chronicle
do
  bash "research/trajectory_verification/$gate.sh" "$dir"
done
python3 -IB "$e/replay_reviews.py" "$dir"
python3 -IB "$e/compare.py" "$dir" | cmp - "$e/compare.txt"
~~~

[chronicle.sh](../../trajectory_verification/chronicle.sh) 检查依赖清单、声明和上批输出的完整字节前缀，要求每个新增模块无编译诊断。仅允许标准依赖 `propext`、`Quot.sound`、`Classical.choice` 的子集。本地在已有冻结依赖上重新编译增量，另以[新内核](local-fresh.log)重放最终导入图。第二次在独立增量目录重跑仓内完整脚本，[末四行原始记录](local-gate.log)含合并摘要与新内核成功标记。两次新内核都退出 0。远端从冻结源码启动。核验总数只计逐项列出的命名声明，其中包含辅助恒等式。原八项和旧各轮均只占原有位置。

## 机证与枚举的区别

* [六个反审块](review-check.txt)按原始代码字节留摘要、退出码及诊断字节数，使用 [replay_reviews.py](replay_reviews.py) 在本地六次独立启动编译器。20 个匿名例未计入 2,187 项，远端 CI 不执行文档块。
* [check_paths.py](check_paths.py) 独立实现同一合成算例的逐拍、分支、预算和价格语义。用整数与有理数枚举名义选择、被拒情形和各预算分界，不读取 Lean 输出。
* [compare.py](compare.py) 先独立生成每行预期，再由 Lean 对原定义求值。按权限、候选序号、输入序号排列，每行依次对照三项编号、组风险是否达标、按自身最高行价和少一单位时的两项资格、逻辑命令与逻辑问答、实际提案与实际问答、旧逐行门检、九项价格分量及总价。问答从整数 1 开始，每次乘 4 再加两倍键号和答复位，仅适用于两个二值键。该例的唯一阻断在第一问之前。拒绝和成功均逐行对照。
* [表摘要](compare.txt)对应无表头、逗号分隔、每行含一个 LF 的 1,616 行输出。为避免把运行测试混作核验定理，`#eval` 只在本地比对脚本中执行。命名证明内的两个代表性完整选择结果由内核归约。预算分界表及所有逐行数据只说明这组指定输入。

## 失败和修订

| 复核时遇到的问题 | 处理及保留范围 |
|---|---|
| 单帧父态与协议都合法，恢复父态后同一回执仍能再用 | [回执键去重](ReceiptUse.md)覆盖当前登记历史与已消费段。不能从中得出事件身份或跨进程唯一性 |
| 同一时点先重植后消费，拍末的票仍相同 | [原反例](review-event.md)保留。对之前已签出的票增加安装后、消费前的复核 |
| 初始票袋或前缀报告可被改写 | [续接攻击](review-joint.md)保留。联合入口只依据从空袋实算的记录，不能以调用者自报的 `row` 充当验收 |
| 旧象征性预算不足以覆盖增量与证据，单组扣费可换掉赢家 | [费用反例](review-cost.md)与[分组反例](review-choice.md)给出逐项数值。新增价格仍是合同单位，不代表物理成本 |
| 初稿若干递归分支改写失败，误用了当前库不存在的有理数引理名及保留字 | 按实际出口拆分、在有限和上推导差额、修正标识。初稿不作验收 |
| 本地临时比对命令曾沿用上轮输出文件名，比较步骤退出 2 | 改用 `ReviewChronicle.out` 直接逐字节核对，并在独立目录再运行本轮仓内完整脚本。临时命令没有进入工作流 |
| 初审的 CurrentRead 和 ReceiptUse 与代码清单原始字节不同 | 原摘要分别为 `0cd38e460554069a0fda517aa67732c7bfb2e6c3077b6e444b640a0b5923410a` 和 `e120b21b3f6fa3fc9777f214602325877def0162852d2253cbbd797358888f49`。逐字节核对为各去掉末尾一空行，终版重放同一反审代码 |

[完整边界](Flow.md)覆盖输入源、时钟、提前停止、作用域、合同单位及枚举开销。没有从日志完整性推断实体事件完整性。
