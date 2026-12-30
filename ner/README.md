# S1 中文法律实体蒸馏实验

**结论为保留研究件，生产继续用现有教师。** 实际 LCA 教师、纯规则和同架构学生已完成三次冻结后对拍。九个学生均可从参数表离线构造 ONNX。保留 tune 供后续研究，补零行版 rows 在独立新作上退步。严禁据此自动脱敏、对外分发或修改生产模型。

- [原证明的适用条件和实验问题](REFERENCE.md)　[实验报告](REPORT.md)　[冻结单](PROTOCOL.md)
- [初次留出](HOLDOUT.md)　[第二次留出](HOLDOUT2.md)　[第三次留出](HOLDOUT3.md)
- [原生分词对拍](CODEC.md)　[宿主接入检查](HOST.md)　[复验回执](results/replay.json)
- [显式参数](results/tune/weights.npz)　[模型清单](results/tune/manifest.json)　[训练记录](results/tune/train.json)　[文件摘要](results/SHA256SUMS)

## 在私有环境重建

以下从研究仓根目录运行。Python 3.12.14、Node 24.22.3、Linux x86-64。只用现有获准本地依赖，精确版本在 requirements.txt。Python 解释器设置为 `PYTHON`，同时使 `python3 -I -B -c "import yaml"` 可用。TS 直接由 Node 运行。模型构建用 NumPy、ONNX 和 ONNX Runtime。推理只需 NumPy、ONNX Runtime 和 Node。仅训练和梯度复查需要 PyTorch CPU。

`LCA` 指向业主授权的 legal-cn-anonymizer 私有检出 d00f7a3f72add414946a770724993a7ca4ad2f58。用本地已有版本或已授权私仓提供的该提交。完整复验需模型 manifest 所列五件、原始 TS、YAML 和合成评测文件。Git LFS 只指针时不能跑教师。首次检出曾只得到 134 字节，启用本地 LFS 后按原提交指定文件恢复，在获准的检出内使用以下两条命令即可复核该件来源。离线已备齐时跳过。

```sh
git -C "$LCA" lfs fetch --include='models/ner-cn-v3/model_int8pc.onnx' --exclude='' origin HEAD
git -C "$LCA" lfs checkout models/ner-cn-v3/model_int8pc.onnx
```

## 仅运行候选

在本机把 `LCA` 设为只读检出路径。下面的模型重建只读取三件已钉分词资源，路径也可直接指向放有三件资源的授权目录。输出位置必须是新目录，安排在仓外。运行后保留 `ner/` 下的 Python 文件、TS 和可信 manifest。不会访问原教师或调用网络。

```sh
export PYTHON=python3
sha256sum --quiet -c ner/results/SHA256SUMS
OUT=$(mktemp -d)
"$PYTHON" -B ner/package_s1.py "$LCA/models/ner-cn-v3" ner/results/tune "$OUT/model"
printf '%s' '双方表示愿意调解。' | "$PYTHON" -B ner/local.py tune "$OUT/model"
```

`local.py` 从标准输入读取单段 UTF-8。输出码位半开区间、原判、分歧位置和 REVIEW_REQUIRED。没有实体也不签发放行。错误退出 2，返回 CLOSED_BLOCK。分段需由宿主处理，超过 512 个含首尾的词元或输入超过 16,384 码位会拒绝。不要将私密内容放在命令行或日志中。示例程序每次都加载模型并启动 Node，不能用热推理时延估计这条命令的开销。

## 从零重建及复验

在全新仓外目录构建、运行及评分。脚本预检源提交及研究文件摘要，不改 LCA。benchmark 不做训练。基准脚本保留每个模型的原始分数、单篇与组批对照、逐案判定及费用。复验脚本核验哈希并独立按案计数，不比较计时浮动。输出目录的上级应存在。

```sh
export LCA=/workspace/ner-lab/lca
export PYTHON=python3
BASE=$(mktemp -d)
node ner/check_host.ts
bash ner/reproduce.sh benchmark "$BASE/validation"
"$PYTHON" -B ner/audit_replay.py "$BASE/validation" "$BASE/audit.json"
```

重做教师采集和全部训练使用单独命令。fit 将按各自定义顺序执行，不接触验收集。需要能载入本地 PyTorch CPU 的解释器。它核对重建清单，遇到运算库或 CPU 导致的浮点差异会中止，保留新输出供独立比较。所有新文件留在目标目录。不要重算后覆盖本仓证据。

```sh
bash ner/reproduce.sh fit "$BASE/refit"
```

离线得分复核可用 `score`、`score2`、`score3` 分别对含原始预测的目录运行，要求相应 scored 目标不存在。预测子命令为 `predict`、`predict2`、`predict3`，要求已有同名 holdout 输入和构建件。未带组号为第一轮。不要将复验次数计作独立数据。

## 资产边界

原 LCA manifest 标注源资产再分发授权待归档。本轮按业主私有研究授权使用，经原仓 LFS 取件。未独立核实对外分发许可。原权重、分词原件、大批训练响应、真实案卷及凭据均不在研究提交中。发布、商业再分发和生产切换均未执行。训练与评测使用不同入口、文件和进程，同一系统账号可见仓内合成生成器，不具备物理隔离的第三方盲评条件。
