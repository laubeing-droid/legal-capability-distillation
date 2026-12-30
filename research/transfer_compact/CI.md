# 证明复核与失败记录

[源码冻结 9f53afc4dfb138c8b6dc103719133e703e56ac5e](https://github.com/laubeing-droid/legal-capability-distillation/commit/9f53afc4dfb138c8b6dc103719133e703e56ac5e) · [GitHub Actions 52705490715 / 163114819609](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52705490715/job/163114819609) · [原始校验日志](ci-lean.log) · [作业字段](ci-job.json) · [注解](ci-annotations.json) · [公理原文](ci-axioms.txt) · [证明目录](INDEX.md)

## 保留口径

[工作流](../../.github/workflows/compact-proof.yml) 沿用已固定的 Lean 4.30.0 及原八条源文件摘要。只在临时目录扩充原驱动；检查顺序见 [check.sh](check.sh)。基线 [4841141](https://github.com/laubeing-droid/legal-capability-distillation/commit/4841141bb4d074968f1f1f55fa33dd59ff7db887) 的 244 项输出逐字节构成当前输出前缀。新增 20 个模块 133 项，合计 377 个互异公开名称，末项 Closure15.joint。25 项不依赖公理，依赖并集仅为 propext、Quot.sound、Classical.choice，无 sorryAx。本次未引入占位证明、自定义公理或本机求值捷径。条数只用于防止缺项或重复。

从官方 job 日志按字节截取最终校验步骤，首行含 `../transfer_refinement/check.sh: OK`，止于 `Checked 377 declarations.`，保留时间戳与编译器输出、通知副本。其余检出、鉴权、环境设置和清理日志不转存。注解按标题 00 到 09 取原始标题和消息，逐段恢复末尾换行。

|对象|SHA-256|
|---|---|
|取回时完整作业日志|`67e550df10669beea666ab8663a7731717013c09204250d5f7f845e6264a17c9`|
|归档步骤 67,130 字节|`4789699279f33d442c5788a428786b156a9f8c44c4976f5697c7f9e6b91db476`|
|公理正文|`ea324383a1eac059b4a3f8af432047ce911f3c91a73679093167c09799d32e69`|

## 核对与复跑

在此目录运行。摘要、注解、两份编译器输出、源码名称与上一轮前缀相互校验。离线核对不代替重编译。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
(cd ../transfer_refinement && sha256sum -c SHA256SUMS)
git diff --exit-code 4841141 HEAD -- ../transfer_refinement ../transfer_math ../controlled ../capacity ../../.github/workflows/refinement-proof.yml
python3 -B audit.py
~~~

已有编译器和[固定源文件](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)时，将 LCA 指向包含 research/math-verify/lean/AnonMathVerify/DistillationBound.lean 的根目录。

~~~bash
LEAN_BIN=/path/to/lean-4.30.0-linux/bin/lean LCA=/path/to/pinned/lca bash check.sh
~~~

托管日志在保留期内可回读。提交归档后再次运行的时间戳和作业编号不同，检查公理正文和源码即可。

~~~bash
set -euo pipefail
repo=repos/laubeing-droid/legal-capability-distillation
id=163114819609
gh api "$repo/check-runs/$id/annotations" --jq '[.[]|select((.title // "")|startswith("Compact audit "))|{title,message}]|sort_by(.title)' | cmp ci-annotations.json -
gh api "$repo/actions/jobs/$id/logs" | sha256sum
~~~

## 未通过的编译及后续修订

[十次失败作业的原始 Lean 错误注解](ci-failures.json)保留下游模块导入失败。只归档公开编译错误。数学反例和假设漏洞见[反审](REVIEW.md)，即使对应提交编译通过仍需修正。

|作业|核查对象|
|---|---|
|52701440710|Binary 的传参类型|
|52701802795、52702069761、52702280266|Interval 与 Surface 的算术界、Batch 计步归纳及其 Shared 下游导入|
|52703041321、52703252821|Clocked 化简与 Bind 的传感证明|
|52703441829、52703686809|Tariff 上界与 Bridge 隐式索引|
|52704314033|联合命题中的旧代理等式替换|
|52705096328|历史编码空列和非空列的分支矛盾，连带影响 Walk、Couple 和联合项|

52704507808 首次联证通过后发现全轴有效性缺口。52705297605 通过读数表和派发表修订。最终冻结作业再核对差额注入、唯一载入、读数键去重和历史位宽。以上均为数学程序的校验，不包含模型实验。
