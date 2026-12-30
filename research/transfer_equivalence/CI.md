# 原始编译回执与复核

[源码冻结 c2ab1c204744e13acd192c7729619475388c3c3f](https://github.com/laubeing-droid/legal-capability-distillation/commit/c2ab1c204744e13acd192c7729619475388c3c3f) · [GitHub Actions 52727850228 / 163189570906](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52727850228/job/163189570906) · [原始校验日志](ci-lean.log) · [作业字段](ci-job.json) · [注解](ci-annotations.json) · [公理原文](ci-axioms.txt) · [证明目录](INDEX.md)

## 覆盖与保存边界

[工作流](../../.github/workflows/equivalence-proof.yml) 固定官方 Lean 4.30.0、原八条源文件和检查驱动。复用旧脚本的临时副本，新增模块顺序见 [check.sh](check.sh)。基线 [b76a1da](https://github.com/laubeing-droid/legal-capability-distillation/commit/b76a1daa15e96d5bff8bcf16dbb4f454cf887d5b) 的 570 项输出逐字节构成当前输出前缀。本次新增 18 个模块、67 项公开声明，共 637 个互异名称。末项 Closure18.joint。35 项不依赖公理，依赖并集仅有 propext、Classical.choice、Quot.sound。无 sorryAx，未引入占位、自定义公理或本机判定捷径。公开声明清单不计文件内私有辅助引理。数量只用于防漏。

从官方作业日志按字节截取最终校验步骤，首行含 `../transfer_contract/check.sh: OK`，止于 `Checked 637 declarations.`，保留时间戳、编译器原文与各段通知。环境、检出、凭据设置与清理日志不转存。取回时对完整作业先算摘要。通知按标题 00 到 09 复原末尾换行。GitHub 在该步骤只返回前十块注解，另以原始日志中连续正文和去通知标记的第二份逐字节比对完整后缀。归档提交另跑同一工作流，作业号见其 GitHub 检查页。

|对象|SHA-256|
|---|---|
|完整作业日志|`319420f2c4dddb3d76d0314b377c004b2b6d9d0da6a0eb512e52d7aaf50c8bda`|
|校验段 110,889 字节|`238d68a368b1ad3aef16681bc3f2df1518392d0021d6b5621e53a767b49f1d4a`|
|公理正文|`2e1da480d7f3bae44c5a9324ced001938abe81eca45aa3b741f4b38c9e0e1abb`|

## 核对与复跑

在此目录运行。摘要、注解、两份编译器输出、源码名称与上一轮前缀相互校验。离线核对不代替重编译。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
(cd ../transfer_contract && sha256sum -c SHA256SUMS)
git diff --exit-code b76a1da HEAD -- ../transfer_contract ../transfer_sparse ../transfer_compact ../transfer_refinement ../transfer_math ../controlled ../capacity ../../.github/workflows/contract-proof.yml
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
id=163189570906
gh api "$repo/check-runs/$id/annotations" --jq '[.[]|select((.title // "")|startswith("Equivalent audit "))|{title,message}]|sort_by(.title)' | cmp ci-annotations.json -
gh api "$repo/actions/jobs/$id/logs" | sha256sum
~~~

## 未通过的编译及修订

[本轮 8 次失败的编译器错误注解](ci-failures.json)包括下游导入失败，保留各版提交和作业链接。数学反例、已修前提和未解决的物理问题见[独立反审](REVIEW.md)。

|作业|提交|错误注解对应的模块|
|---|---|---|
|[52723549906](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52723549906/job/163175064110)|[a4a6acd](https://github.com/laubeing-droid/legal-capability-distillation/commit/a4a6acdd475d9ae137094c1c5d0a43558b36d4f6)|Compare18|
|[52723753728](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52723753728/job/163175748250)|[63a5d36](https://github.com/laubeing-droid/legal-capability-distillation/commit/63a5d36a4b06f2368ef692c76a34c007a0e4feaf)|Compare18|
|[52724001288](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52724001288/job/163176572575)|[0eca8aa](https://github.com/laubeing-droid/legal-capability-distillation/commit/0eca8aa4cd58fad6fa44be684ed9b88d0f524dd7)|Graph18|
|[52724573206](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52724573206/job/163178521659)|[33b466d](https://github.com/laubeing-droid/legal-capability-distillation/commit/33b466d3d68987b924e3d7cd43b9c2b520c3a441)|Heads18|
|[52725533729](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52725533729/job/163181769552)|[3cd4c1f](https://github.com/laubeing-droid/legal-capability-distillation/commit/3cd4c1fb87882adeeebd5cbcd0cabd261f98abb0)|Routes18|
|[52726318880](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52726318880/job/163184440419)|[1cdc46b](https://github.com/laubeing-droid/legal-capability-distillation/commit/1cdc46bd84f91e3305a79d733fdb785e953f8649)|Delivery18|
|[52727120764](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52727120764/job/163187094589)|[969499e](https://github.com/laubeing-droid/legal-capability-distillation/commit/969499e7d945bae4da866abefb3f294ec2e2b1fc)|Closure18、Prune18|
|[52727470371](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52727470371/job/163188268442)|[ca7dfc1](https://github.com/laubeing-droid/legal-capability-distillation/commit/ca7dfc153c76d9f634e06afa814cae33c0b42c53)|Closure18、Delivery18、Protected18|

[首版联合证明 0db6e98](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52726617457/job/163185391315) 首次通过 632 项。后续加入了主动删除非零系数及逐门计入误差的证明，原始 570 项保持。注解可能截断，具体错误和版本以上列作业为准。
