# 受控小网的反向构造与验收边界

**[阅读论文和统一架构总图](METHOD.md)**　正文 §2.1 给出输入、接口、状态、读写权限与两条反馈路径。§2.2–2.7 集中论证**可观测性、可操作性、可解释性、稳定性、可组合性、资源约束**，§2.8 对照逐项证明与未证边界。

[既有机检](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52668348737)与[八项增补机检](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52670650739)已通过。Lean 检查有前提的声明。正文另核可达域、反例、真实权重和工程回执。**尚未证明一个小网能够接管教师的真实工具纠错。** 本次没有下载模型、训练、运行模型、改盲测或替换生产系统。

|问题|可复核结论|边界|
|---|---|---|
|哪些差异要保留|按允许的延续细化当前等价类。仿射状态下从真实观测和转移的行空间取基可得最小线性状态与下一步公式|要给出可达域、侧信息、事件词和算子。相同当前输出不足以合并|
|如何反求小网|相邻分段的跳变在同一超平面上一致时可解出共享 ReLU 系数。非 NER 构造现时需要 2 维，保留下一轮需 3 维|[算例](example.json)为纸面函数的有理检验，未当成模型成绩|
|两个头能共享多少|由 Qwen 原档关系表，在每格误差至多 $5\times10^{-7}$、指定 48 个输入、无旁路仿射读出下，各组最少 24 维，联合恰需 47 维|查询分组由研究者指定。无新输入性能、完整前端成本或模型 MB 结论|
|线性可解能否干预|原 ONNX 末层指定七坐标解长约 114.567，超过归一化球直径。放开坐标最小长度约 2.231，仍受起点限制|仅指单个内部变量的实数域，不代表可生成对应文本或改变法律事实|
|不同成功路径如何保留|P 组 4 个通过目标各有 5 种动作序列、2 种核验前依赖图。G 组一对序号相同却要撤销旧证明|字符组也通过该 4 项。教师回执后响应缺测，不能归因于教师|
|何时准许第二轮与局部替换|给出误差传播、干预像空间、受保护节点的依赖闭包、复算净收益与跨域不退判据|未获实际条件损失、耗时与分布保证，不能称加速或收敛|

## 阅读顺序

1. [研究正文](METHOD.md) 第 1–2 节给出依据和六项契约。第 3–5 节给出保真条件、反求公式及容量区间。第 6–8 节推导层间误差、共享复算、版本替换和整案界。
2. [原始权重与内部信号](EVIDENCE.md)和[工具轨迹](TRACES.md)分别说明强证据与反例。[外部来源](EXTERNAL.md)记录 DeepSeek、GLM、Qwen、Kimi、Ouro 核查边界与 2026 年工具评测实现。Ouro 原文访问受限，未据此设参数或声称验证。
3. [NER 产品口径](PRODUCT.md)独立保留。旧回归与失败数据仍有效。[原八条的历史记录](../../ner/REFERENCE.md)保留，检查范围见正文。
4. [来源摘要](sources.json)、[数值回执](verification.txt)、[初次云端缺编译器的历史记录](lean_status.txt)、[当前文件摘要](SHA256SUMS)、[总账](../LEDGER.md)。

## 离线复算

在仓库根目录运行，使用现有 Python 3.12。只读源码和输入，不自动取数或安装。以下第一组仅需标准库，逐字节核对算例和真实历史日志摘要，核旧回归、风险公式及既存数值证书间的一致性。没有原件的项输出 SKIP。

```sh
sha256sum -c research/controlled/SHA256SUMS
python3 -B research/controlled/verify.py
```

完整复算使用已有授权检出，须含对应本地 Git 对象、B4 原件与 LCA 实体文件。云端实测路径如下。Qwen 读取三份归档，LCA 使用已有 ONNX 1.20.1 解析图。两者均不执行模型。私有上游缺失时不向外找副本。

```sh
set -eo pipefail
cd /workspace/legal-capability-distillation
/workspace/ner-lab/venv/bin/python3 -B research/controlled/verify.py \
  --b4 /workspace/b4-original/B4 \
  --lca /workspace/ner-lab/lca \
  --math /workspace/capacity-notes/reference.git \
  | cmp - research/controlled/verification.txt
```

其他机器替换四个目录及 Python 路径即可，也可单独给 `--b4` 或 `--lca` 复算一份证书。`--math` 与 `--lca` 同用。数值判定以精确分数为准，跨运行时若只有显示近似字段不同应单列核查，不能略过摘要不符。

## Lean 交接

仓相对路径为 [Controlled.lean](Controlled.lean) 与 [Contracts.lean](Contracts.lean)。前者导入 Std，后者复用前者，编译器为 **Lean 4.30.0**。原版云端本地脚本在缺编译器时返回 2，保留当时的记录。后续 [GitHub Actions](../../.github/workflows/lean-proof-check.yml) 在独立运行器校验发行包与原始依赖，编译原八条、容量声明、受控网络及增补声明。检查源码与公理输出，遇 `sorryAx` 失败。

下列命令仅使用家机已安装编译器真路径，不能指向版本管理器。可在家机 Bash 中执行。

```sh
export LEAN_BIN=/absolute/path/to/lean-4.30.0/bin/lean
bash research/controlled/check_lean.sh
```

若只有 Windows 原生工具，从仓根在 PowerShell 运行，替换首行实际位置。用空目录保留编译和公理清单。脚本不依赖 Lake。

```powershell
$Lean = 'D:\path\to\lean-4.30.0\bin\lean.exe'
$Version = & $Lean --version
if ($LASTEXITCODE -ne 0 -or $Version -notmatch 'version 4\.30\.0([ ,)]|$)') { throw 'Lean version' }
$Build = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString())
New-Item -ItemType Directory -Path $Build | Out-Null
Copy-Item research/controlled/Controlled.lean $Build
Copy-Item research/controlled/Contracts.lean $Build
$Previous = $env:LEAN_PATH
Push-Location $Build
try {
  $env:LEAN_PATH = $Build
  & $Lean -o Controlled.olean Controlled.lean
  if ($LASTEXITCODE -ne 0) { throw 'compile' }
  & $Lean -o Contracts.olean Contracts.lean
  if ($LASTEXITCODE -ne 0) { throw 'compile Contracts' }
  $Names = 'necessary','descends','commonResponse','frame','twoPass','positiveGain','signedPass','hinge','recoverHeads','delayed'
  $NewNames = 'logDiameter','localEqualsFull','certifiedChoice','retryStable','compatibleCuts','replacePair','protectedRead','fundedRetry'
  $Lines = @('import Contracts') + @($Names | ForEach-Object { "#print axioms Controlled.$_" })
  $Lines += @($NewNames | ForEach-Object { "#print axioms Contracts.$_" })
  [IO.File]::WriteAllLines((Join-Path $Build 'Audit.lean'),[string[]]$Lines)
  & $Lean Audit.lean | Tee-Object -FilePath audit.log
  if ($LASTEXITCODE -ne 0 -or (Select-String -Path audit.log -Pattern 'sorryAx' -Quiet)) { throw 'audit' }
  Write-Output $Build
} finally {
  $env:LEAN_PATH = $Previous
  Pop-Location
}
```

复核每条 `#print axioms`，留编译器版本、源码摘要、完整标准输出与错误、退出码。`necessary` 和 `descends` 是确定延续与像上读出，`commonResponse` 是同码共同响应，`frame` 是拓扑不干扰，`twoPass` 和 `positiveGain` 是两轮误差与区间收益，`signedPass`、`hinge`、`recoverHeads`、`delayed` 是整数实现及延迟差异。其余矩阵、实数、统计与工程前提属于正文推导和有限数值证书，未写成全套 Lean 定理。原八条、前作及数学仓 4.36 的源均未改写。

## 交付边界

新增声明及其前提见正文 §2.8。实际覆盖、开关代价、整案条件失配率、产品安全与家机速度均未获证。核心缺口是同一教师在真实新回执前后的可对齐内部信号和合法动作证据。后续实机和工程验证须另经业主确认。
