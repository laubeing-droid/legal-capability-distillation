# 受控小网的反向构造与验收边界

**[阅读论文和统一架构总图](METHOD.md)**　正文 §2.1 给出输入、接口、状态、读写权限与两条反馈路径。§2.2–2.7 集中论证**可观测性、可操作性、可解释性、稳定性、可组合性、资源约束**，§2.8–2.9 对照一般条件、联合主定理与未证边界。

**[数学闭环覆盖表](METHOD.md#29联合主定理与数学闭环覆盖表) · [联合主定理](Closure.lean#L165-L202) · [证明与验收差异](CI.md) · [69 项公理原文](ci-axioms.txt)**

§4 的同一整数算例在 4,913 个输入上满足六项合同，其中 1,271 个保留判断。两次精确查询的无旁路消息恰需 13 位。该算例的局部更新比直接重算多 4 次核心运算。§8 给出按可见前缀选择多条可行路径的条件和有限轨迹风险上界。

[既有机检](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52668348737)、[八项增补机检](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52670650739)和[联合证明机检](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52674795019)已通过。Lean 检查有前提的声明。正文另核可达域、反例、真实权重和工程回执。**尚未证明一个小网能够接管教师的真实工具纠错。** 本次没有下载模型、训练、运行模型、改盲测或替换生产系统。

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

[联合主定理](Closure.lean)依次使用 [Joint](Joint.lean)、[Reach](Reach.lean)、[Contracts](Contracts.lean)、[Controlled](Controlled.lean) 和[既有容量证明](../capacity/Capacity.lean)。[反求](Hinges.lean)与[轨迹](Trajectory.lean)分别检验独立命题。原 T4、容量证明和其他原始文件不改写。正式版本使用 **Lean 4.30.0**。[工作流](../../.github/workflows/lean-proof-check.yml)在独立运行器核验编译器与依赖文件，[检查脚本](check_lean.sh)编译并按原 T4 检查名与各模块公开定理名生成公理表。任一缺失或出现 `sorryAx` 即失败。

本地只使用已有的编译器与固定源文件。`LCA` 为本地 `legal-cn-anonymizer` 检出根，须有[此版 T4](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)。用 Bash 和 GNU 工具在仓根运行，输出中的 `Build directory` 对应完整编译及公理日志目录。

```sh
export LEAN_BIN=/absolute/path/to/lean-4.30.0/bin/lean
export LCA=/absolute/path/to/legal-cn-anonymizer
bash research/controlled/check_lean.sh
```

Windows 原生 PowerShell 可用以下等价编译清单，首两行换成本地真路径。该段供本机复核，云端 CI 实际执行 Bash。

```powershell
$Lean = 'D:\path\to\lean-4.30.0\bin\lean.exe'
$LcaRoot = 'D:\path\to\legal-cn-anonymizer'
$ErrorActionPreference = 'Stop'
$Version = & $Lean --version
if ($LASTEXITCODE -ne 0 -or $Version -notmatch 'version 4\.30\.0([ ,)]|$)') { throw 'Lean version' }
$Source = Join-Path $LcaRoot 'research/math-verify/lean/AnonMathVerify/DistillationBound.lean'
if ((Get-FileHash $Source -Algorithm SHA256).Hash -ne '8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1') { throw 'T4' }
$Build = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString())
$Dependency = 'AnonMathVerify/DistillationBound'
New-Item -ItemType Directory -Path (Join-Path $Build 'AnonMathVerify') -Force | Out-Null
Copy-Item $Source (Join-Path $Build "$Dependency.lean")
$Modules = 'Controlled','Contracts','Reach','Trajectory','Hinges','Joint','Closure'
Copy-Item research/capacity/Capacity.lean $Build
foreach ($Module in $Modules) { Copy-Item "research/controlled/$Module.lean" $Build }
$Previous = $env:LEAN_PATH
Push-Location $Build
try {
  $env:LEAN_PATH = $Build
  $All = @('Capacity') + $Modules
  foreach ($Module in (@($Dependency) + $All)) {
    & $Lean -o "$Module.olean" "$Module.lean"
    if ($LASTEXITCODE -ne 0) { throw "compile $Module" }
  }
  $Lines = @($All | ForEach-Object { "import $_" })
  $Lines += @(Get-Content "$Dependency.lean" -Encoding UTF8 | Where-Object { $_ -match '^#print axioms ' })
  foreach ($Module in $All) {
    foreach ($Line in (Get-Content "$Module.lean" -Encoding UTF8)) {
      if ($Line -match '^theorem (\w+)') { $Lines += "#print axioms $Module.$($Matches[1])" }
    }
  }
  [IO.File]::WriteAllLines((Join-Path $Build 'Audit.lean'),[string[]]$Lines)
  $Log = & $Lean Audit.lean
  if ($LASTEXITCODE -ne 0 -or ($Log -match 'sorryAx')) { throw 'audit' }
  [IO.File]::WriteAllLines((Join-Path $Build 'audit.log'),[string[]]$Log)
  foreach ($Line in $Lines) {
    if ($Line -match '^#print axioms (.+)$') {
      $Name = $Matches[1]
      if (-not (Select-String -Path audit.log -SimpleMatch "'$Name'" -Quiet)) { throw "missing $Name" }
    }
  }
  Write-Output $Build
} finally {
  $env:LEAN_PATH = $Previous
  Pop-Location
}
```

## 交付边界

[逐项公理记录与差异](CI.md)对应冻结证明提交，公开声明的前提见正文 §2.8–2.9。可执行整数定义用于数学证明，完整教师、真实工具响应、设备资源和产品安全均未由此测得。独立数学核验通过后按既定顺序进入隔离工程验收。旧 NER 产品实验不重开。
