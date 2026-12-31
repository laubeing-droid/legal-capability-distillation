# 复验记录

固定[基准 381d7db](https://github.com/laubeing-droid/legal-capability-distillation/commit/381d7db424d820134986d04887d36973740cb79a)和[本批源码 bab06bb](https://github.com/laubeing-droid/legal-capability-distillation/commit/bab06bbfff1815cbee390eb4c72263eda82c3e7c)。[12 件代码](code.sha256)为九个模块、模块清单、[编译核验脚本](../../trajectory_verification/relay.sh)及原[工作流](../../../.github/workflows/trajectory-proof.yml)。在上轮基础上增加一项后续检查。表中工作流取[仅更改时限的复核提交 7cfa64a](https://github.com/laubeing-droid/legal-capability-distillation/commit/7cfa64aa84db93cf2cf756e516cba73c25e9c905)。沿用[既有公开参考](../continuation/Sources.md)、[交接六件](input.sha256)与[数学原件八件](math.sha256)。来源摘要与 Lean 导入是两类记录。

## 首次超时记录

[首轮远端作业 164082739689](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52993797779/job/164082739689) 在第 18 步被 GitHub 取消。[作业记录](52993797779/job.json)保留了逐步结果，[运行器注释](52993797779/timeout.json)给出 1 小时的超时原因。[原始第 4465 至 4467 行](52993797779/stop.log)先有累计声明摘要与输出校验，随后取消，缺少最后的新内核成功标记。该次不计为通过。原始日志二次回读一致，395752 字节，SHA256 为 8145b03522b6b4357a50ec33391fcf77be0beb81c83706820d738b0847814c26。

复核时只把本分支工作流作业时限从 60 分钟调到 75 分钟，仍从源码执行全部步骤。离线核验将时限还原后核对[首轮清单](52993797779/code.sha256)中的工作流摘要，并比较其余 11 项与复核清单逐行相同。

## 先核归档

在含本归档的干净提交根目录执行。Python 3.10 及以上，使用标准库并保留断言。下列检查不联网。

~~~bash
set -euo pipefail
e=research/trajectory_evidence/relay
(cd "$e" && sha256sum -c SHA256SUMS)
python3 -IB "$e/verify.py"
python3 -IB "$e/catalog.py" | cmp - "$e/PROOFS.md"
python3 -IB "$e/check_echo.py" | sha256sum
~~~

[核验脚本](verify.py)从旧原件和[本批新增段](additional-axioms.txt)拼回完整依赖输出，逐段查摘要、具名声明顺序与唯一性、标准公理、远端提交、作业编号及重放标记。若持有 [job 164113299379](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/53002903875/job/164113299379) 的原始日志，可用[行号区间](53002903875/segments.json)核实际截取字节。参数从左到右为复核作业原始日志、含嵌套摘要的交接目录、按清单文件名平放的数学源码目录和首轮超时作业原始日志。可以从右向左依次省略。

~~~bash
python3 -IB "$e/verify.py" "$RAW_JOB_LOG" "$HANDOFF_DIR" "$MATH_FILES_DIR" "$CANCELLED_LOG"
~~~

## 再由源码重放

沿用 Lean 4.30.0、同版 leanchecker 和原 [DistillationBound.lean](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)。原摘要为 `8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1`。`LEAN_BIN` 指向编译器绝对路径，`LCA` 指向含上述文件的仓库根。继续在同一 shell 中执行。

~~~bash
log=$(mktemp)
bash research/trajectory_verification/frozen-a.sh | tee "$log"
test "$(grep -c '^Build directory ' "$log")" = 1
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
for gate in joined r34 r78 r917 r18 r1921 continuation fields scope chronicle sharedrun frontier slotindex relay
do
  bash "research/trajectory_verification/$gate.sh" "$dir"
done
python3 -IB "$e/replay_reviews.py" "$dir"
python3 -IB "$e/compare.py" "$dir" | cmp - "$e/compare.txt"
(cd "$dir" && LEAN_PATH="$dir" "$LEAN_BIN" -j2 --stdin) < "$e/batch.lean" | cmp - "$e/batch.csv"
~~~

[首轮本地重放](local-fresh.log)在原冻结依赖上重新编译本批，第二次在单独目录使用仓内脚本重新生成同一输出，[末四行](local-gate.log)含增量检查与新内核重放标记。远端由冻结源码开始。新模块逐一拒绝编译诊断，具名声明只许标准 `propext`、`Quot.sound`、`Classical.choice` 的子集。计数不含匿名例、私有引理与求值。

## 三种独立核对

1. [四个匿名例](review-check.txt)分属[早期历史与跨键攻击](review-echo.md)和[未来标签访问反例](review-horizon.md)。每段单独导入、核原代码块 SHA256、编译退出码和诊断字节数。见[重放脚本](replay_reviews.py)。
2. [独立 Python](check_echo.py)按原协议对每个回执重放真实前缀。[差分程序](compare.py)调用 Lean 原始回执检查、续读、单键递推与完整单键账本核验。[对照结果](compare.txt)包括查询与四列 CSV 摘要。
3. [整包复算](batch.lean)逐行比较已发布的 IndexedGate.execute 和 RelayGate.execute。先比完整事件列或同时拒绝，再核对分项及总价。[原始输出](batch.csv)中 T 为封账核验，L 为发送切点，probe 为新路线是否实际启用、命中或落回旧核验。核验程序用 Python 按记录的停点及访价独立重算组费用、通过项回执价和双方加总。没有用给定报价推断是否应当放行。

### 差分域

从 BatchCases.events 取长度 p 为 0、1、4、6、7、8 的合法前缀。后缀长度 m 取 0 至 3，整数 n 取 0 至 8 的 m 次方减一。按含前导零的 m 位八进制从高位到低位生成后缀，每个新序号是 p 加上后缀内从零开始的位置。字母表含另一业务键的要约或确认、本键首次确认、旧代清除、重试确认、失效回声、改代确认及与重试冲突的清除。按顺序输出 p、m、n 和原回执通过位，十进制 ASCII 逗号分隔，无表头，行末为 LF。

| 范围 | 通过回执检查 | 拒绝 | 核实内容 |
|---|---:|---:|---|
| 全部为 k，含空列 | 68 | 1,486 | 逐行比较新旧回执判决及完整账本 |
| 含 j | 126 | 1,830 | Python 和 Lean 交叉核原检查，单键账本两侧都由名册拒绝 |

总计 3,510 行、33,888 字节。裸回执通过不代表单键账本通过。1,956 行含 j 的记录没有计入单键递推的直接验证量。输出可以在本地从两个小程序重新生成。

## 实际编译器调用点

云端 Linux x86_64，Lean 4.30.0。在上述编译目录中执行

~~~bash
(
  cd "$dir"
  export LEAN_PATH="$PWD"
  for m in ReceiptGate EchoFold GroupReuse RelayGate
  do
    "$LEAN_BIN" -j2 -c /dev/stdout "$m.lean" | sha256sum
  done
)
~~~

| 模块 | 生成 C 的 SHA256 | 已核对的行 |
|---|---|---|
| ReceiptGate | 130438e3845631e479d7eb1ebdf11eb6dc44199ec40711eeb79d369c286278d9 | 157 历史状态，172、134 回声选择，271、302 先判决再追加 |
| EchoFold | ad898322a06dd9752d01795d0ee3c61258dde72d5be595f9af149acc73ec548a | 600、602、611 决策与更新，328、507 追加与读取，660、669 名册先于回执递推 |
| GroupReuse | 9676a7682bb7a9279ba4bfba6d3f1855ae8211d896c3580860a74d4de8c901fb | 237、247 封账与范围，286 检查材料，259、348 两个扫描分支，185 选中行复核 |
| RelayGate | 9cdcb0f8479e883c565b8572889ff63e5176e55dbd7d2b412a0c078b32f2816e | 245 旧收尾，256、267、288 新侧仍核账本、原证明库存与正向匹配 |

这些调用点仅核实具体版本中的控制流。未从生成 C 推断每次扩容、内存回收、硬件延迟或能耗。

## 过程记录

第一次在已有独立差分模块的目录调用干净构建脚本时，脚本检测到 EchoFold 已存在并退出，未计入通过。保留该次回执后重新取上批冻结目录构建。试稿曾在投影等式化简时递归过深，改为分开证明时点条件和任务字段。直接要求内核约化完整业务账单也未成功，最终由既有成功证据、前缀覆盖、全组计费等式及核过的局部计算组合推出。没有改动历史任务、原假设或编译门槛。逐件检查的具名声明和本地有限对照分开保存。

独立求值脚本首次将两处更新包的字段换行放置时未能通过 Lean 解析，已调整该段排版并将入口单独定义为 runAll，先验编译再求值。首次失败的尝试不计入对照。此次改动仅在独立求值记录中，不改变已提交的候选与证明。
