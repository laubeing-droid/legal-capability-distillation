# 原始编译回执与复核

[源码冻结 0e905dcb6d936855a88ec8984f4fa4a1a2523422](https://github.com/laubeing-droid/legal-capability-distillation/commit/0e905dcb6d936855a88ec8984f4fa4a1a2523422) · [GitHub Actions 52720350882 / 163164270898](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52720350882/job/163164270898) · [原始校验日志](ci-lean.log) · [作业字段](ci-job.json) · [注解](ci-annotations.json) · [公理原文](ci-axioms.txt) · [证明目录](INDEX.md)

## 覆盖与保存边界

[工作流](../../.github/workflows/contract-proof.yml) 固定官方 Lean 4.30.0、原八条源文件和检查驱动。复用旧脚本的临时副本，新增模块顺序见 [check.sh](check.sh)。基线 [f4994b6](https://github.com/laubeing-droid/legal-capability-distillation/commit/f4994b605687361d8365681a59459d6a78ed2d16) 的 477 项输出逐字节构成当前输出前缀。本次新增 17 个模块、93 项公开声明，共 570 个互异名称。末项 Closure17.joint。33 项不依赖公理，依赖并集仅有 propext、Classical.choice、Quot.sound。无 sorryAx，未引入占位、自定义公理或本机判定捷径。公开声明清单不计文件内私有辅助引理。数量只用于防漏。

从官方作业日志按字节截取最终校验步骤，首行含 `../transfer_sparse/check.sh: OK`，止于 `Checked 570 declarations.`，保留时间戳、编译器原文与各段通知。环境、检出、凭据设置与清理日志不转存。取回时对完整作业先算摘要。通知按标题 00 到 09 复原末尾换行。归档提交另跑同一工作流，作业号见其 GitHub 检查页。

|对象|SHA-256|
|---|---|
|完整作业日志|`bac161da10da50157390a3fbe63f1a9e3eae7100019e0d87ab00baedf8ea161b`|
|校验段 98,777 字节|`7b046d2280ac02503892f8ade6fcfd444e868ba68697bf7b021ea2e064a0c44a`|
|公理正文|`a26371629fdfcec583683064cd3a96f2514f0501b4ee85315d823fca41a6c346`|

## 核对与复跑

在此目录运行。摘要、注解、两份编译器输出、源码名称与上一轮前缀相互校验。离线核对不代替重编译。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
(cd ../transfer_sparse && sha256sum -c SHA256SUMS)
git diff --exit-code f4994b6 HEAD -- ../transfer_sparse ../transfer_compact ../transfer_refinement ../transfer_math ../controlled ../capacity ../../.github/workflows/sparse-proof.yml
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
id=163164270898
gh api "$repo/check-runs/$id/annotations" --jq '[.[]|select((.title // "")|startswith("Contract audit "))|{title,message}]|sort_by(.title)' | cmp ci-annotations.json -
gh api "$repo/actions/jobs/$id/logs" | sha256sum
~~~

## 未通过的编译及修订

[本轮 7 次失败的编译器错误注解](ci-failures.json)包括下游导入失败，保留各版提交和作业链接。数学反例、已修前提和未解决的物理问题见[独立反审](REVIEW.md)。

|作业|提交|错误注解对应的模块|
|---|---|---|
|[52715911108](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52715911108/job/163149359002)|[691a0c9](https://github.com/laubeing-droid/legal-capability-distillation/commit/691a0c96b8ae7d1fdc69930936157c3e57375fb0)|Fitting|
|[52716140483](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52716140483/job/163150133686)|[8a2fdb8](https://github.com/laubeing-droid/legal-capability-distillation/commit/8a2fdb8c5b5c8253364fd69d97f9075574f07233)|Meaning、Kernel17、Journeys、Fitting|
|[52716412105](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52716412105/job/163151071623)|[bbbeeb8](https://github.com/laubeing-droid/legal-capability-distillation/commit/bbbeeb8db45d200c7c2a32b39195a4396ab211e9)|Repair、Meaning、Kernel17|
|[52716726272](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52716726272/job/163152160442)|[57eab44](https://github.com/laubeing-droid/legal-capability-distillation/commit/57eab44f91ef0309d57b702b9b23390c575c7e5d)|Bandwidth|
|[52718203896](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52718203896/job/163157084683)|[9150714](https://github.com/laubeing-droid/legal-capability-distillation/commit/915071416a255a9e19089657eb0ccb9c6c120ee9)|Swap17|
|[52718794675](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52718794675/job/163159047979)|[4683483](https://github.com/laubeing-droid/legal-capability-distillation/commit/4683483c8c7c625e89474a8d9e92e42d823c6037)|Signed、Issue17、Swap17|
|[52719502377](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52719502377/job/163161420286)|[3f1a550](https://github.com/laubeing-droid/legal-capability-distillation/commit/3f1a55048b9bf3b771191ada60301347ff2e1dae)|Closure17、Charge17|

[8070ff2](https://github.com/laubeing-droid/legal-capability-distillation/commit/8070ff2) 首次接上共同档案，[da09ac7](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52719136275/job/163160195727) 通过 567 项，[bbfab8d](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52719766500/job/163162311735) 通过 568 项。该版编译的原始日志含完整打印，但 Actions 注解接口的本组仅返回前 10 块共 450 行。离线前缀断言因此失败。最终按完整行每块至多 3999 字节分组，交叉读取两份原始打印及全部注解，不放宽断言。另在保序后偏置反转的反例上追加删行后重新审定的证明。早期失败回执是工作流逐模块错误注解，可能有截断，完整运行以各链接为准。
