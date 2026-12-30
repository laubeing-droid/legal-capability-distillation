# 数学证明的构建与复核

[总命题](Release.lean) · [论文](METHOD.md) · [反审](REVIEW.md) · [分段公理注解](ci-annotations.json) · [按顺序还原的原文](ci-axioms.txt)

## 证明冻结点

- 基线 `37f0f0bbba068018c08a57fe82023c8d035fb957`，保留 [既有联合证明及失败记录](../controlled/CI.md)。本轮未重新运行旧枚举和业务实验。
- 证明源码 `2b8c44021a8c37f6795312555a2dadc905c05136`，[GitHub Actions 52682077548，作业 163038322757](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52682077548/job/163038322757)。作业使用 Lean 4.30.0，所有编译和声明检查步骤均成功。
- 原依赖 `DistillationBound.lean` 来自 [d00f7a3](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)，SHA-256 为 `8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1`。完整编译器校验、工作流权限和依赖位置见[原工作流的增量](../../.github/workflows/lean-proof-check.yml)。
- 原始注解只提取该检查的标题和消息，按 00 至 08 排序。每段消息后恢复一个换行。共 182 个互异公开定理名，原 69 项逐字节保留，新增 18 个模块 113 项。依赖并集仅 `propext`、`Classical.choice`、`Quot.sound`，22 项无公理依赖，无 `sorryAx`。正文中的连续数学、信息论和外部前提不在此数内。公理原文 SHA-256 为 `d279e02f55d5c04e97f11031beabdde44e7d85b3e3fb19e06e6c355f0b800f65`。

## 独立复核

在本目录执行。第一个代码块可离线核对归档，不能替代重新编译。第二个代码块使用已备妥的编译器和已有依赖，不安装组件。第三个代码块供具有公开仓库只读访问条件的人核对冻结作业返回内容。

```bash
sha256sum --check SHA256SUMS
python3 -B - <<'PY'
import json, re, hashlib
from pathlib import Path
parts = json.loads(Path("ci-annotations.json").read_text())
assert [p["title"] for p in parts] == [f"General transfer audit {i:02d}" for i in range(9)]
body = "".join(p["message"] + "\n" for p in parts)
assert body == Path("ci-axioms.txt").read_text()
assert hashlib.sha256(body.encode()).hexdigest() == "d279e02f55d5c04e97f11031beabdde44e7d85b3e3fb19e06e6c355f0b800f65"
old = Path("../controlled/ci-axioms.txt").read_text()
assert body.startswith(old)
def names(s):
    return re.findall(r"^'([^']+)'", s, re.M)
expected = names(old)
modules = re.search(r"^modules=\((.*)\)$", Path("check.sh").read_text(), re.M)[1].split()
for module in modules:
    source = Path(module + ".lean").read_text()
    expected += [module + "." + n for n in re.findall(r"^theorem (\w+)", source, re.M)]
assert names(body) == expected and len(set(expected)) == len(expected) == 182
assert "sorryAx" not in body
print("OK", len(modules), len(expected))
PY
```

```bash
LEAN_BIN=/path/to/lean-4.30.0-linux/bin/lean LCA=/path/to/pinned/lca bash check.sh
```

```bash
set -o pipefail
gh api repos/laubeing-droid/legal-capability-distillation/check-runs/163038322757/annotations \
  --jq '[.[]|select((.title // "")|startswith("General transfer audit "))|{title,message}]|sort_by(.title)' |
  python3 -B -c 'import json,sys; assert json.load(sys.stdin)==json.load(open("ci-annotations.json"))'
```

## 中间构建记录

中间更改与失败均留在同一分支。失败行记录首个实质错误，依赖缺失导致的后续报错不重复计数。

|提交|作业|结果与修订|
|---|---|---|
|f18dc0e|[52678647138](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52678647138)|整数转换、函数约简与递归尾项展开失败，改显式等式|
|76840b4|[52678947418](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52678947418)|正部非扩张的分支多余，收紧分类|
|9ffc4b4|[52679218255](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52679218255)|文件名与命名空间不一致，编译前检查拒绝|
|01af1f2|[52679428984](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52679428984)|逐头偏差尚未引入指标，化简无进展|
|9e60e06|[52679796810](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52679796810)|通过反求、预算与图内联合证书|
|e4181c6|[52680064148](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52680064148)|可达归纳族的作业参数多传一次|
|3f4652f|[52680202055](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52680202055)|通过观察动作与逐头分差|
|422a73a|[52680415651](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52680415651)|教师焦点不等式中函数应用未先约简|
|6ff85ec|[52680740540](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52680740540)|通过端到端抽象路径和独立业务核验|
|c5e6b54|[52680931334](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52680931334)|修订接受分支的归纳变量多一个|
|eaf83d8|[52681177841](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52681177841)|布尔等价的自动化简循环，改用单次应用|
|ba0d747|[52681376820](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52681376820)|位流分支、文档注释次序和可判守卫化简失败|
|701f96a|[52681573433](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52681573433)|总集成声明误用保留字，改为 unpackImage|
|582c468|[52681690632](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52681690632)|计费布尔条件与命名冲突，拆分门的两种情形|
|59d8259|[52681924518](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52681924518)|比较器共享化后归纳等式未匹配，先处理递归项|
|2b8c440|[52682077548](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52682077548)|证明冻结通过，公理原件已回读|
