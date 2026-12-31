# 第八包复核记录

[代码提交](https://github.com/laubeing-droid/legal-capability-distillation/commit/751686babfd75b71932ac95f7489903b84bc89d3) · [GitHub Actions 53018488262](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/53018488262) · [汇总原行](ci/logs/164167785636.log) · [逐声明索引](PROOFS.md) · [独立复核](Cross.md)

## 实际新增与复用

上次已验基准是 [8ce1326](https://github.com/laubeing-droid/legal-capability-distillation/tree/8ce1326d17d5adcfc55baf6c5ee3200e16c711d4/research/trajectory_evidence/ci-batches)。旧 2,434 项共 180,802 字节，逐字保留。原八条从既有冻结基座进入。新增 15 个 Lean 模块分三批，三份入口、三份文件摘要及 [stages](../../trajectory_verification/ci/stages) 末尾登记共构成 [22 件改动](ci/code.sha256)。旧证明、工作流和缓存算法均未更动。新增声明含辅助推导与反例，数量不能代表独立能力数。这三批为依次扩展的审计入口，不能从共同导入推出已构造一个适用于全部场景的网络。

|核验|范围|累计大小|作业实际秒数|
|---|---|---:|---:|
|[构建](ci/logs/164165508789.log)|上次 15 批复用，15 个新增模块编译| |33|
|[ReviewP8Core](ci/logs/164165799482.log)|2435–2487，新增 53|184,690|172|
|[ReviewP8State](ci/logs/164165799537.log)|2488–2519，新增 32|186,909|251|
|[ReviewP8Rules](ci/logs/164165799471.log)|2520–2551，新增 32|189,140|209|
|[汇总](ci/logs/164167785636.log)|18 批，15 retained 和 3 fresh|189,140|12|

[运行](ci/run.json)和[作业元数据](ci/jobs.json)记录五项全过，42 步成功。三个重放作业同时起步。首个作业启动至最后完成共 302 秒，各自时长合计 677 秒，均包含运行器准备等费用。旧运行 1,195 秒是完整冷启动，不能把两个不同工作量的墙钟相除称为模型加速。本次只对三个新的累计入口分别执行 Lean 4.30.0 的 `leanchecker --fresh`，各自仍会核共同祖先。CI 没有执行视觉推理。

本次确实命中旧缓存。构建日志的 Cache hit、Cache restored、A_PREFIX_REUSED 15 与[上次成功汇总](../ci-batches/logs/164156939802.log)和[原指针](prior.json)相符。本次 [A_VERIFIED_PREFIX](../verified-prefix.json)来自本次成功汇总原行，末批审计 SHA256 为 `0528a12a15ea8a6b6ef5e100e866a80c28506cf91a9ae9c16038158ea8435db8`。递增指针会随以后的正式证据变化，重放本轮应检出本轮归档提交。上轮脚本则应使用上轮归档提交。

五份原始作业日志合计 143,109 字节，各从 GitHub 读两次并逐件比较。保留[完整摘要、字节数和原行号](ci/segments.json)及 65 条原始行，未随附无关运行器资料。没有错误标记或 sorryAx。声明依赖清单只允许 propext、Quot.sound、Classical.choice 或无公理。核对的 compiled 工件号 18351517054，压缩包 83,430,779 字节，SHA256 为 `5000c4a1380f3582b2b0e59472f2037fab2dba48031b0611857da9cb23659b1b`。其中 batch.tar.zst 的摘要为 `ecc0f83f8a636af3e0d5413b63b0b8ab22752717417c14a4639a611b712590b5`。直接解出 ReviewRelay 和三份新增输出，与本地基于已验前缀编译所得逐字节相同。旧批原始工件与本批工件均限时存放，不把可重建的大包推入代码仓。

## 失效反测和复算

[离线试验](cache.py)在临时 Git 副本逐次只改一份源码的注释，从原 [batches.py](../../trajectory_verification/ci/batches.py) 读取真实树键、解包、计算最长前缀、删除失配产物、选出待核矩阵。使用两次真实编译包，归档状态代替在线状态查询。它验证选择及清理逻辑，不在公开分支故意破坏源码，也未把改过的版本当作通过。更改冻结源还会触发原校验清单的约束。具体输出见 [cache.txt](cache.txt)。若缓存不可得，可独立复核实际 CI 命中与三份新回执，无法仅凭这些摘录重造同字节的历史编译包。

在本次归档提交的仓库根目录执行下列命令。视觉离线复验需要已有 Pillow。其余 Python 核对使用标准库。verify.py 另可传含五个原始 `作业号.log` 文件的目录，按整件摘要和原行号逐字核摘录。

```sh
set -euo pipefail
p=research/trajectory_evidence/p8
(cd "$p" && sha256sum -c SHA256SUMS)
python3 -IB "$p/verify.py" | cmp - "$p/ci/result.txt"
python3 -IB "$p/construct.py" | cmp - "$p/construct.json"
python3 -IB "$p/rules.py" | cmp - "$p/rules.json"
python3 -IB "$p/vision/check.py" | cmp - "$p/vision/check.txt"
python3 -IB "$p/vision/shape.py"
python3 -IB "$p/match.py" | sha256sum
```

如持有两份已授权且摘要吻合的历史 batch.tar.zst，在包含代码提交的 Git 工作区可再执行以下命令。

```sh
python3 -IB "$p/cache.py" "$OLD_BATCH" "$P8_BATCH" | cmp - "$p/cache.txt"
```

如需从冻结源码完整复算，使用已备 Lean 4.30.0 的 LEAN_BIN 和原八条证明所在的 LCA 根目录。旧 [frozen-a.sh](../../trajectory_verification/frozen-a.sh) 固定源码树及原始八条 SHA256，依次执行原各批脚本是同一核查的串行形式。下面的全量重建命令供复核，本轮实际复用了旧前缀。

```sh
set -euo pipefail
v=research/trajectory_verification
p=research/trajectory_evidence/p8
export PATH="$(dirname "$LEAN_BIN"):$PATH"
tmp=$(mktemp -d)
bash "$v/frozen-a.sh" | tee "$tmp/frozen.log"
out=$(sed -n 's/^Build directory //p' "$tmp/frozen.log")
test -d "$out"
while read -r stage; do bash "$v/$stage.sh" "$out" </dev/null; done < "$v/ci/stages"
LEAN_PATH="$out" "$LEAN_BIN" -j2 --stdin < "$p/Match.lean" > "$tmp/finite"
python3 -IB "$p/match.py" | cmp - "$tmp/finite"
sha256sum "$tmp/finite"
```

本轮在云端对[两个顶点的小图、三件作业的调度和双状态机](Match.lean)作独立 Python [穷举复算](match.py)。图 23,328 行、调度 125 行、状态机 256 行，共 23,709 行逐字节相同，SHA256 为 `e1163bda5ad41aa04e07de909ea932c599cf61f87160e6b29d1d5b5b7aa29dad`。这些是独立有限检查，图中的输出哨兵 999 只用来序列化这个小域内的缺值。Lean 一般证明使用掩码。开发中停止过一次过慢的范围证明草稿，改用逐项代数展开，修正过标识符和折叠索引改写。未把编译草稿当作通过结果。业务误检、保真限制和反向成本在[实测](vision/README.md)及[反审](Cross.md)中保留。
