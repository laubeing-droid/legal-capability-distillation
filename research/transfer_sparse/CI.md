# 原始编译回执与复核

[源码冻结 5b1cb48371c4c4edd0988621d69a4fe265c57828](https://github.com/laubeing-droid/legal-capability-distillation/commit/5b1cb48371c4c4edd0988621d69a4fe265c57828) · [GitHub Actions 52712794025 / 163138922035](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52712794025/job/163138922035) · [原始校验日志](ci-lean.log) · [作业字段](ci-job.json) · [注解](ci-annotations.json) · [公理原文](ci-axioms.txt) · [证明目录](INDEX.md)

## 覆盖与保存边界

[工作流](../../.github/workflows/sparse-proof.yml) 固定官方 Lean 4.30.0、原八条源文件和检查驱动。复用旧脚本的临时副本，新增模块顺序见 [check.sh](check.sh)。基线 [ab7886c](https://github.com/laubeing-droid/legal-capability-distillation/commit/ab7886cc9e649bcf41e204338f2355434255afe5) 的 377 项输出逐字节构成当前输出前缀。本次新增 19 个模块、100 项公开声明，共 477 个互异名称。末项 Closure16.joint。27 项不依赖公理，依赖并集仅有 propext、Classical.choice、Quot.sound。无 sorryAx，未引入占位、自定义公理或本机判定捷径。公开声明清单不计文件内私有辅助引理。数量只用于防漏。

从官方作业日志按字节截取最终校验步骤，首行含 `../transfer_compact/check.sh: OK`，止于 `Checked 477 declarations.`，保留时间戳、编译器原文与各段通知。环境、检出、凭据设置与清理日志不转存。取回时对完整作业先算摘要。通知按标题 00 到 09 复原末尾换行。归档提交另跑同一工作流，作业号见其 GitHub 检查页。

|对象|SHA-256|
|---|---|
|完整作业日志|`db6e6eebcd10fc2938cb76eafe2400261875a1610946d8257e0292ee816f9d2a`|
|校验段 83,477 字节|`576a8a31da88c1cecd43f58177a0ecb5c39312121d3e87ad0a40d5ecbe28dd09`|
|公理正文|`770903b1448ca208a6d305a9355f8b1ed344c81993f5925894f2cbf15e86275e`|

## 核对与复跑

在此目录运行。摘要、注解、两份编译器输出、源码名称与上一轮前缀相互校验。离线核对不代替重编译。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
(cd ../transfer_compact && sha256sum -c SHA256SUMS)
git diff --exit-code ab7886c HEAD -- ../transfer_compact ../transfer_math ../controlled ../capacity ../../.github/workflows/compact-proof.yml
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
id=163138922035
gh api "$repo/check-runs/$id/annotations" --jq '[.[]|select((.title // "")|startswith("Sparse audit "))|{title,message}]|sort_by(.title)' | cmp ci-annotations.json -
gh api "$repo/actions/jobs/$id/logs" | sha256sum
~~~

## 未通过的编译及修订

[本轮 10 次失败的编译器错误注解](ci-failures.json)包括下游导入失败，保留各版提交和作业链接。数学反例、已修前提和未解决的物理问题见[独立反审](REVIEW.md)。

|作业|提交|错误注解对应的模块|
|---|---|---|
|[52708626614](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52708626614/job/163125070800)|[9e72630](https://github.com/laubeing-droid/legal-capability-distillation/commit/9e72630ca74beb81241a1cb682a1300a06dcb4a8)|Window|
|[52708890602](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52708890602/job/163125945882)|[77deb51](https://github.com/laubeing-droid/legal-capability-distillation/commit/77deb51472e29685d9e9c40915d2d36d2f2f1196)|Price|
|[52709876546](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52709876546/job/163129208518)|[07ab49c](https://github.com/laubeing-droid/legal-capability-distillation/commit/07ab49c9ffb94dc10a5d6851dd07d25ab3ccbb5a)|Prune、Panel|
|[52709936839](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52709936839/job/163129405198)|[ea29b94](https://github.com/laubeing-droid/legal-capability-distillation/commit/ea29b94bea75710078a4ee9951f92739beabb407)|Capacity16、Prune、Panel|
|[52710158178](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52710158178/job/163130125359)|[91d2803](https://github.com/laubeing-droid/legal-capability-distillation/commit/91d28039491db30f212f5f8aa52d6f569ca1854e)|Align、Panel|
|[52710760064](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52710760064/job/163132120827)|[8abebbc](https://github.com/laubeing-droid/legal-capability-distillation/commit/8abebbc71569969111c257dcb1e8cae42ae2ff79)|Invoice|
|[52711038220](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52711038220/job/163133036899)|[b029a19](https://github.com/laubeing-droid/legal-capability-distillation/commit/b029a19b6ced8bf26dfec440bc5d22dfece2fffa)|Closure16、Attach|
|[52711260358](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52711260358/job/163133796558)|[e8cbd7b](https://github.com/laubeing-droid/legal-capability-distillation/commit/e8cbd7bbb6349ee769059145ee3d6457feba4e73)|Closure16、Replay|
|[52711646043](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52711646043/job/163135106494)|[c3a2096](https://github.com/laubeing-droid/legal-capability-distillation/commit/c3a2096fd73b33f7f1ee466090f5579253213634)|Closure16、Saving|
|[52712568493](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52712568493/job/163138176477)|[dcb7268](https://github.com/laubeing-droid/legal-capability-distillation/commit/dcb72683b5e906d0d4b5179d03804e13b0b06378)|Closure16、Balance|

中间提交 [e49fd7e](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52711873067/job/163135862116) 已通过 472 项。反审确认当时的严格节省仅比较基础数值费。随后新增分项合成及串行条件下总预留比较，保留原数值界和多分支路径定理。
