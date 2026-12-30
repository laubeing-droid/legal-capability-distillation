# 联合命题复核与原始证据

**证明冻结** [3c50d032e6b24c14f73fe343d3cafd2f986c88db](https://github.com/laubeing-droid/legal-capability-distillation/commit/3c50d032e6b24c14f73fe343d3cafd2f986c88db) · [Actions 52698816957 / 163092971158](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52698816957/job/163092971158) · [只读作业字段](ci-job.json) · [Lean 原始步骤日志](ci-lean.log) · [检查注解](ci-annotations.json) · [编译器公理输出](ci-axioms.txt)

[工作流](../../.github/workflows/refinement-proof.yml) 使用已校验发行包的 Lean 4.30.0。原始八项所在文件按 [原固定证据](../transfer_math/CI.md) 的提交和摘要编译。后续只在临时树扩充原驱动模块清单，未改原证明。新证据包含原 182 个公开项的完整字节前缀。增量 15 个模块、62 个公开项，共 244 个互异名称，末项 `Bounded.refinement`。24 项不依赖公理。其余依赖并集仅 `propext`、`Classical.choice`、`Quot.sound`。无 `sorryAx`，没有用声明占位、跳过证明或本机求值替代推导。条数仅用于检查缺失和重复。

**保留方式。** 从官方作业日志逐字节截取最后一次校验步骤中，首行含 `../transfer_math/check.sh: OK` 至 `Checked 244 declarations.` 的区域，连同时间戳和通知副本保存。未打包检出、鉴权、环境设置和清理信息。作业完整日志读取时 SHA-256 为 `635b2925245d0779eacc1dded93520140a5c3c1518e0fbfcc0b1932fe9e7b9fe`，归档的 43,655 字节区间为 `f33bcd6cc2763b18b99d4f79c59829322345ff26aa8593b3ada3167973a84343`。注解只取原始标题和消息，按 00 至 08 排序，消息间及末尾恢复换行。公理正文 SHA-256 为 `f2a553a6b5867bdc05bc4c76b41c764aace8f944a41199863f1ac5065b5e91fa`。

## 复核

在本目录校验摘要、旧目录、原始输出与每个源码名称。`audit.py` 只读本地，不用于替代重新编译。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
(cd ../transfer_math && sha256sum -c SHA256SUMS)
git diff --exit-code f83f3d1 HEAD -- ../transfer_math ../controlled ../capacity ../../.github/workflows/lean-proof-check.yml
python3 -B audit.py
~~~

在已有编译器与已核依赖的条件下运行。`LCA` 指向包含 `research/math-verify/lean/AnonMathVerify/DistillationBound.lean` 的目录。

~~~bash
LEAN_BIN=/path/to/lean-4.30.0-linux/bin/lean LCA=/path/to/pinned/lca bash check.sh
~~~

有公开库读取条件时可回读注解和原日志。托管方可清理过期日志，本目录保留了上述原始区间。

~~~bash
set -euo pipefail
repo=repos/laubeing-droid/legal-capability-distillation
id=163092971158
gh api "$repo/check-runs/$id/annotations" \
  --jq '[.[]|select((.title // "")|startswith("Refinement audit "))|{title,message}]|sort_by(.title)' |
  cmp ci-annotations.json -
gh api "$repo/actions/jobs/$id/logs" | sha256sum
~~~

## 失败与修订

[八个失败作业的 Lean 错误注解](ci-failures.json) 保留首次错误及其下游连带错误。部分提交并行排队，相同错误在修复到达前会出现第二次。

|作业|结果与修订|
|---|---|
|52695531683、52695601619|`Recover` 名称解析令化简失败，显式限定命名空间。旧工作流恢复原版，旧作业 52695601345 通过|
|52695787815、52695935345|单位脉冲归纳缺少否定成员分支，显式处理|
|52696117067|`Wiring` 化简列表标点解析错误，分隔后 52696312606 通过|
|52696588831、52696813421、52696995127|混合累计、固定语法、首版联合命题先后通过。反审指出缓存来源仍有可利用的自由度|
|52697502871、52697624463|缓存长度证明缺少映射参数，修正后 52697751376 通过|
|52698131178|同头约束、重定标端口、位费与中断计价通过|
|52698485123|除法符号替换推断错常值输入，显式指定常值输入向量后 52698630761 通过|
|52698816957|明确写出分组和列号，清除未使用参数警告，联合证明重新编译通过|

只有编译输出和声明依赖属于此处核验。真实文件来源、连续纸证和实际设备能力须按[反审表](REVIEW.md)区分。
