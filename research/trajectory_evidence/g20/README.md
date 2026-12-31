# G20 两批候选的统一验证

[具体反证和审查范围](REVIEW.md) · [被否定的命题正文](../../trajectory_verification/g20/Closure20.lean#L2123) · [两批原件编译失败](rejections/index.tsv) · [新增公理依赖](additional-axioms.txt) · [后交 R1、R2 的独立审查](purpose/README.md)

**小例的主路失败。** 原命题声称压缩头计 3 次乘加，确定性复算是 4。更直接的障碍是，名义输入在第 64 号节点越界，受检执行没有产物。这张图无法支持所声称的同案成功和资源下降。一般条件命题仍然成立。后交两份理论原稿只做了独立审查和有限反例复算，不在本次 Lean 审计分母中。

## 输入和结论

| 版本 | 原件 | 核验提交 | 变化 |
|---|---|---|---|
| A 冻结目录 | [98dc8b1](https://github.com/laubeing-droid/legal-capability-distillation/tree/98dc8b1bcb7a0a931f2d1ae8391f93e3d4a064f5/research/trajectory_controlled) | [第一轮独立 CI](../52913064877/README.md) | 原 1064 项、A 新增 56 项和 91 项，合计 1211 |
| G 首批 | [13 件摘要](inputs/78872fe.sha256) | [9ce9497](https://github.com/laubeing-droid/legal-capability-distillation/commit/9ce9497df6dca228e9e5d129eee8c95bb13ac84c) · [输入摘要](inputs/9ce9497.sha256) | 六个模块，联合证书 11 个字段 |
| G 最终差额 | [8 件摘要](inputs/3353a94.sha256) | [e21cfbd](https://github.com/laubeing-droid/legal-capability-distillation/commit/e21cfbd5a0a335f4993c0ac04a49f4f0ece645ee) · [输入摘要](inputs/e21cfbd.sha256) | 更换两份 Lean 原稿，对照三个加强的注意力陈述、12 个最终证书字段，另保留首批向量比较 |

两批为同一候选的先后版本，不能累加。作者给出的 92 条公开命题，91 条按对应版本的陈述机证，1 条驳回。十条新增诊断含该反证。故核对对象为 1211 + 91 + 10 = **1312 个唯一公开声明**。原先的正面见证名没有进入通过清单。辅助引理、命题定义与重复打印均未计入。按模块分解如下。

| 模块 | 作者命题 | 沿用陈述获证 | 被否定 | 另增诊断与反证 |
|---|---:|---:|---:|---:|
| Transport20 | 14 | 14 | 0 | 0 |
| TeacherSufficiency20 | 12 | 12 | 0 | 0 |
| AttentionDAG20 | 22 | 22 | 0 | 0 |
| TransformerStackDAG20 | 15 | 15 | 0 | 0 |
| GeneralizationCost20 | 18 | 18 | 0 | 0 |
| Closure20 | 11 | 10 | 1 | 10 |

## 如何复核

[工作流](../../../.github/workflows/trajectory-proof.yml)只匹配 A 候选证明输入，权限为内容只读。使用既有固定 Lean 4.30.0 和原八条证明的固定来源、版本与 SHA256。[冻结入口](../../trajectory_verification/frozen-a.sh)核十棵输入树及 A 的逐级清单。[合并入口](../../trajectory_verification/joined.sh)按清单从源码编译六个模块，要求无诊断并核对所有公开声明的次序、唯一性、标准公理白名单和输出摘要，再用全新内核重放 Joined 的导入图。审计一条声明的公理依赖与验证一个根的导入图是两项检查。

在本目录执行以下只读核对。compare.py 需要本地 Git 对象库含[首批交接](https://github.com/laubeing-droid/legal-capability-distillation/commit/78872fe89ed2aeed3a509780a340aee6ac8433c0)、[最终交接](https://github.com/laubeing-droid/legal-capability-distillation/commit/3353a94184dbe893b4108e6d76fbc4969636e359)与表中两份 A 提交。它不访问网络。声明对照只做冻结源码的文本核查，语义差异见复核表。

~~~bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -IB compare.py
python3 -IB purpose/counterexamples.py | cmp - purpose/output.txt
cat ../../trajectory_controlled/rectified/local-axioms.txt additional-axioms.txt | sha256sum
gzip -dc rejections/3353a94-Closure20.log.gz | tail -24
~~~

合并输出共 100438 字节，SHA256 为 d86d9d8fe94549275f39199f17f8e99b2b295003bfc48b2f3ca43cedf2e92997。原 1211 项的输出是完整字节前缀，SHA256 为 55f7fc8fe4fc31ff79ed9638060fae5922fba5f66c1f93fec843c6b6a11850c1。两版输出相同，只表示名字及列出的公理依赖相同。三项允许依赖为 propext、Classical.choice、Quot.sound。

### 原件失败与复现条件

[原始诊断](rejections/)按来源提交和模块命名，无损压缩，索引给出解压后的字节数、摘要、带位置的错误及警告行数。错误可级联，注意力模块两次触达 100 条错误的编译上限，其后另有一条上限退出提示。不要据此推算独立错误总数。前五个文件各自只导入 Closure19。Closure20 依赖前五个模块，原件无法全部一同构建，故两个版本分别以该版已修复的五个依赖检查未经改动的 Closure20。最终原稿第 2208 行的接口失配按最终注意力签名核验。

复现失败时，在隔离空目录放入对应交接版的单份原文件，LEAN_PATH 指向已通过对应版工作流的构建目录，执行 `lean -j1 模块名.lean`。禁止用同名旧产物替代最终依赖。这里的失败来自本地 Lean 原件检查，远端作业验证的是对应的修复提交。

## 远端原始记录

| 远端作业 | 结果 | 原日志字节数及 SHA256 | 保留原始行 |
|---|---|---|---|
| [首批 52914799432](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52914799432/job/163820592838) | [7 步通过](52914799432/job.json) | 248232 · c75f64ff01f9e78efa586739238024ee978a56ce137e74af7e1d0ab44fa6b69c | [A](52914799432/lean.log) 221–2541、2546–2547 · [合并](52914799432/g20.log) 2563–2723 · [运行器](52914799432/runner.log) 2735 |
| [最终 52915569448](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52915569448/job/163823132323) | [7 步通过](52915569448/job.json) | 248448 · 8a9224469cc75f8ccf2ecaba324daf64ce86166c97020d68b86d4e977852b1ba | [A](52915569448/lean.log) 223–2543、2548–2549 · [合并](52915569448/g20.log) 2565–2725 · [运行器](52915569448/runner.log) 2737 |

两个作业都通过了逐声明核对和内核重放。两份日志各有一条作业结束后的 GitHub 运行器警告。固定的 checkout 动作声明 Node.js 20，运行器强制使用 Node.js 24。本地首次日志收集将所有运行器警告也列为拒绝，因而两次中断。核对原始行后单列这条警告，并检查证明输出、错误、依赖和摘要。没有修改 CI 或省略警告。保留编译输出与时间戳，去掉凭据处理、临时路径和无关运行器信息。job.json 只含作业和步骤的验收字段。

在服务端仍保留完整日志时，以下命令可对照原件。日志过期后仍可离线核对上述节选和摘要。

~~~bash
set -euo pipefail
dir=$(mktemp -d)
gh api repos/laubeing-droid/legal-capability-distillation/actions/jobs/163820592838/logs > "$dir/first"
gh api repos/laubeing-droid/legal-capability-distillation/actions/jobs/163823132323/logs > "$dir/final"
sha256sum "$dir/first" "$dir/final"
sed -n '221,2541p;2546,2547p' "$dir/first" | cmp - 52914799432/lean.log
sed -n '2563,2723p' "$dir/first" | cmp - 52914799432/g20.log
sed -n '2735p' "$dir/first" | cmp - 52914799432/runner.log
sed -n '223,2543p;2548,2549p' "$dir/final" | cmp - 52915569448/lean.log
sed -n '2565,2725p' "$dir/final" | cmp - 52915569448/g20.log
sed -n '2737p' "$dir/final" | cmp - 52915569448/runner.log
~~~
