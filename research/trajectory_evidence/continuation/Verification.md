# 复核与失败记录

## 输入和运行

从本次证据提交的干净仓库根目录执行。只需本仓、[原工作流](../../../.github/workflows/trajectory-proof.yml)指定的 Lean 4.30.0 与同版 leanchecker、已固定的八条原证明文件和系统 Python 3 标准库。环境变量 `LEAN_BIN` 指向 Lean 可执行文件，`LCA` 指向已有源目录。旧步骤会核对原证明相对位置和摘要。其版本为 [d00f7a3](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)，SHA256 为 `8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1`。

~~~bash
set -euo pipefail
e=research/trajectory_evidence/continuation
(cd "$e" && sha256sum -c SHA256SUMS)
python3 -IB "$e/verify.py"
python3 -IB "$e/catalog.py" | cmp - "$e/PROOFS.md"
python3 -IB "$e/check_repair.py" | cmp - "$e/check_repair.txt"
python3 -IB "$e/check_value.py" | cmp - "$e/check_value.txt"
log=$(mktemp)
bash research/trajectory_verification/frozen-a.sh | tee "$log"
test "$(grep -c '^Build directory ' "$log")" = 1
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
for gate in joined r34 r78 r917 r18 r1921 continuation fields
do
  bash "research/trajectory_verification/$gate.sh" "$dir"
done
python3 -IB "$e/replay_reviews.py" "$dir"
~~~

每一次完整重建均使用新的输出目录。仅复核归档时，前五个检查不要求装入 Lean。`verify.py` 检查代码、前缀、依赖和已归档原始片段，不能取代内核重放。匿名例在本地以每块独立的 Lean 进程执行，不计入远端命名声明数。另重放 [ReadSupport](ReadSupport.md) 中的可执行例，比较[原返回值](dependency-example.txt)。

另有原始作业日志和公开来源副本时，可按次序增加可选参数。第一个是终版作业 163928064136 的原始日志，第二个是[六份来源](input.sha256)所在目录，第三个是将[八份数学源码](math.sha256)按各自文件名放在同层的目录。核对原始作业时按 [segments.json](52947334696/segments.json) 取闭区间，保留原行末和时间戳逐字节比较。

~~~bash
python3 -IB "$e/verify.py" "$RAW_JOB_LOG" "$HANDOFF_DIR" "$MATH_FILES_DIR"
~~~

## 失败原件与处理

| 检查对象 | 实际失败或反例 | 最终边界 |
|---|---|---|
| 候选初稿 | 按树递归时先在实参内部选择子树，Lean 未能识别结构递减。试用的列表引理也有本版本不可用的名称 | 将递归调用分别写在两个严格子树上，使用现有引理或自定义逐项归纳。对照查重后删去与 SeriesWatch.selectedRun 重复的证明 |
| 时钟及增量账簿 | 双项同日排序无法直接靠归约结束。集合对齐成立，顺序却可逆转 | 单独核对排序保持。所有待办与发出比较仍按多重集。见 [SeriesWatch](SeriesWatch.md) 和 [交叉反例](review-watch.md) |
| 导入日志 | 对同树的正确日志不保证备忘记录的版本、族或水位 | 验版本与族、逐项对源，再重建订阅。水位和完整源由外部保证。[原例](review-read.md) |
| 最优修复 | 联动禁令可能要求在某行全部失配项外再排除其他项 | 保证仅涵盖逐键锁和非负可加费用。保留[联动反例](review-core.md) |
| 动作订单 | 最早只验展平序列，跨槽的超额重试且末项失败仍能通过 | 按段绑定并查预算与末项。初稿和反审片段摘要、旧条件复现以及修订后对拍见[策略复核](review-policy.md) |
| 编码器 | 常量编码可能抹去相反应答。只读首项的解码器能放过第二个写入。重复同键应答的编码时刻也会重复 | 通用入口回读完整标签并查推进。[通用入口反例](review-joint.md) 保留。单键专用入口额外拒绝夹带，[独立重测](review-field.md)仍显示重释和时钟风险。重复同键被拒的限制保留 |
| 预检脚本 | 初次组合检查时外层命令分组语法错误，中断于重放之前 | 更正外层运行命令，从新目录按已提交脚本重跑。中断和去重前输出均不作为验收依据 |
| 旧版预检 | 1,994 项过渡版检查未退出时同路径脚本又被更新。旧进程在内核调用后报 `line 81: n: command not found`，退出 1 | 废弃该次预检。主体从独立目录重新编译并完成 2,000 项检查，补证再以同一主体输出验证 2,007 项。提交版脚本校验摘要和末行成功标记。复验使用固定提交，运行中不要改写正在读取的脚本 |

命名声明只按 [目录](PROOFS.md) 的完整名称核验。允许 Lean 标准依赖 `propext`、`Classical.choice` 和 `Quot.sound`，脚本拒绝非名单依赖及禁用构造。旧命题没有重新编号。代码提交一新增八个模块，提交二只加完整字段校验模块及其独立重放步骤。首轮与补证各自提交后按远端 Git 对象读回，分别核对 11 与 4 个变更路径。工作流在两轮都变更，合计 14 个不同路径。完整历史可在两个代码提交中分别查看。
