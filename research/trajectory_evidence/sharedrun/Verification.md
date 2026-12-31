# 怎样复核跨工作者派发和收费结论

## 先固定原件

基准为[上批 7aff393](https://github.com/laubeing-droid/legal-capability-distillation/commit/7aff393d6251ff1e2882810c7c1934ce390eaacc)。沿用[原有公开来源](../continuation/Sources.md)、[交接六件的清单](input.sha256)、[参考源码八件的清单](math.sha256)和[上批事件与签出条件](../chronicle/Flow.md)。哪些旧定义直接导入、哪些只作对照，见[接续说明](Closure.md)。引用资料的摘要只能标识文本版本。

[3afdf96](https://github.com/laubeing-droid/legal-capability-distillation/commit/3afdf9685e4cff0f0e45208ba91aeae41bcb2eeb) 的[源码清单](code.sha256)含 14 个 Lean 模块、一份模块清单、[编译脚本](../../trajectory_verification/sharedrun.sh)与[原工作流](../../../.github/workflows/trajectory-proof.yml)。工作流只追加本批检查，沿用原读取权限、工具版本和超时。代码提交与证据提交分开，后者没有改变证明输入。

## 不调用 Lean 的核对

在包含本证据的提交根目录执行。须保留 Python 3.10 及以上版本的断言。

~~~bash
set -euo pipefail
e=research/trajectory_evidence/sharedrun
(cd "$e" && sha256sum -c SHA256SUMS)
python3 -IB "$e/verify.py"
python3 -IB "$e/catalog.py" | cmp - "$e/PROOFS.md"
python3 -IB "$e/check_slots.py" | sha256sum
~~~

[verify.py](verify.py)按原顺序拼回旧段和[本批依赖输出](additional-axioms.txt)，逐段核对长度、摘要、声明顺序、唯一性和标准公理集合，检查远端提交、步骤、重放标记和归档原行。本次合并输出的前 162,266 字节应与原 2,187 项逐字相同。[证明目录](PROOFS.md)的行号从代码生成，序号与输出顺序一致。

若另持 [job 164003164309](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52969947922/job/164003164309) 原始未改写日志，可按[原始行号](52969947922/segments.json)逐字复核截取内容。后两个参数可依次省略，分别指向含嵌套摘要的六件公开交接目录与按清单文件名平放的八件数学源码目录。

~~~bash
python3 -IB "$e/verify.py" "$RAW_JOB_LOG" "$HANDOFF_DIR" "$MATH_FILES_DIR"
~~~

## 从冻结源码重放

沿用 Lean 4.30.0、同版 leanchecker 和原 [DistillationBound.lean](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)。原件 SHA256 为 `8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1`。环境变量 `LEAN_BIN` 指向编译器绝对路径，`LCA` 指向含上述目录的仓库根。继续在同一 shell 执行。

~~~bash
log=$(mktemp)
bash research/trajectory_verification/frozen-a.sh | tee "$log"
test "$(grep -c '^Build directory ' "$log")" = 1
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
for gate in joined r34 r78 r917 r18 r1921 continuation fields scope chronicle sharedrun
do
  bash "research/trajectory_verification/$gate.sh" "$dir"
done
python3 -IB "$e/replay_reviews.py" "$dir"
python3 -IB "$e/compare.py" "$dir" | cmp - "$e/compare.txt"
~~~

脚本核对旧导入与清单，逐个从源码编译新增模块，拒绝编译诊断。逐项读取依赖，只允许 `propext`、`Classical.choice`、`Quot.sound` 的子集，随后在新内核重放导入树。合并计数含辅助等式、固定例及反例，不按项数推断任务覆盖率。

## 独立检查的范围

* [顺序](review-order.md)、[消息](review-wire.md)、[账单](review-bill.md)和[联合入口](review-joint.md)四个反审文件各有一段可重放 Lean 代码。四段各含 3、5、6、3 个匿名例。[原检查记录](review-check.txt)依次给出文件名、块号、代码字节摘要、退出码、诊断字节数。[重放脚本](replay_reviews.py)每段另启编译器。这 17 个例子不计入具名声明。
* [check_slots.py](check_slots.py)按[固定字母表](check_slots.md)生成全部 8⁵ 条串。[compare.py](compare.py)另调用 Lean 求值原定义，逐行对照十个字段和换行。[结果](compare.txt)给出 Lean 输入与 814,202 字节 CSV 的摘要。单独执行 Python 只能核一侧。两侧一致的范围限于该表的派发、等待、失败、封存与已发报价。它没有覆盖任意长度、外部清空是否可信或完整业务履约。
* 文档反审和两侧求值均由本地执行。远端重放的是具名声明及其依赖。归档分别保存，求值结果没有充当证明。

## 留下失败和修订

| 核对时发现的问题 | 处理和仍需外证的条件 |
|---|---|
| 两个工作者各自从空状态成功，事后连续重放掩盖双写 | [恢复反例](RecoveryView.md)保留两种执行。共同槽需要真实的跨工作者排他和持久记录 |
| 单键核对通过仍可漏掉另一键，或遗漏清空后的迟到生效消息 | 核对完整登记域、独立调用单和[逐项原消息](../../trajectory_verification/sharedrun/RawReply.lean)。宿主漏交整段材料仍无法凭空发现 |
| 只凭短行和末态可漏掉未登记行、发送时失效的旧票或中途撤权 | [登记与逐段复核](../../trajectory_verification/sharedrun/TaskBridge.lean)绑定实际行、时钟与每笔发送前缀。不能恢复已发生的外部效果 |
| 初稿使用了门禁保留字命名派发函数，排序归约也曾卡住 | 函数改名 `decideStep`。在[算例](../../trajectory_verification/sharedrun/BatchCases.lean)证明规范列有序，应用库中归并排序对有序列保持原值的引理。保留原排序定义 |
| 首次本地截取日志时，临时脚本将作业号的第二位误录为 7，身份断言拒绝 | 重新核对运行号、实际 job 164003164309、代码提交与 17 个步骤后修正该位，保留身份检查。两次直接回读原始日志逐字节相同 |
| 初次本地编译与发布版的 WeaveRead 原字节不同 | 初版摘要 `cb04dee9aceb754aa99d7e472e34fb3c9f32f6e163974fabe5212ea59b6f2785`。终版只去掉末尾一空行，摘要 `67cca5e82c76d7ba9447ce53b77ae5f4f8259962eb859e5465e3b76399946216`，两版的声明依赖输出逐字相同 |

[首次本地重放](local-fresh.log)使用上述初次编译版本。[第二次本地重放末四行](local-gate.log)来自在单独目录中对发布版执行的完整增量脚本。两次本地重放独立退出，远端由冻结源码重新编译。实际事件来源、不可撤销效果、独立账单和共同费用口径仍须另行核实。
