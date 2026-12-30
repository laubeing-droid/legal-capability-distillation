# 联合主定理的复核记录

[正文及覆盖表](METHOD.md) · [同一候选](Joint.lean) · [主定理与调度](Closure.lean) · [原始公理输出](ci-axioms.txt) · [复算入口](README.md)

## 对应版本

以 [93000ef](https://github.com/laubeing-droid/legal-capability-distillation/commit/93000efff8916c699614524e5188be2753f02420) 为本轮起点。冻结证明源码为 [db01d70d815415d7e813c8463c8f9c3cb740b2aa](https://github.com/laubeing-droid/legal-capability-distillation/tree/db01d70d815415d7e813c8463c8f9c3cb740b2aa/research/controlled)。在 [Actions 52674795019](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52674795019) 的 [lean 作业 163014392503](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52674795019/job/163014392503) 中，校验官方 Lean 4.30.0、原始依赖及容量声明、受控网络声明三个步骤均成功。作业起止为 UTC 2026-12-30 03:55:24 至 03:55:50。此时间包含 CI 准备工作，不是网络推理延迟。

[论文与证明合卷 944d827](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52675509506)再次通过。已按相同顺序回读全部公理，内容与证明冻结提交逐字节相同。后续排版、实数插值推导与阅读链接独立于此机检。

**原件口径。** [ci-axioms.txt](ci-axioms.txt) 是作业 163014392503 五条 `Lean axiom audit 00` 至 `04` 注解的消息正文，按编号重排，每段末尾还原换行。完整运行日志以 GitHub 作业页为准。文件 SHA-256 为 `02c266e7726bd7159ed4c2288d0ee08eb285ecc1fbdb1e79e62439df27c36f9a`。逐名与 T4 原有八个检查名和其余模块公开定理核对，69 名无重漏。所列依赖只见 `propext`、`Quot.sound`、`Classical.choice`，无 `sorryAx`。私有辅助引理通过调用它们的公开定理检查，未单独计数。检查没有覆盖正文全部实数证明，也不校验真实环境前提。

|检查组|公开检查数|验证内容|
|---|---:|---|
|T4 原件、Capacity、Controlled、Contracts|8 + 7 + 10 + 8|原条件声明，保留源码与历史|
|Reach、Hinges|2 + 4|可区分延续的位数、拼接、精确与带噪反求|
|Joint、Closure|10 + 10|同一双头实现的接口、保护、扰动、消息位数、计算证据、调度、主定理及见证|
|Trajectory|10|非预知、可行路径、反例、存活质量与风险承接|

以下命令只读公开 CI，须在仓根执行。使用现有 GitHub CLI 即可。在有对应 Git 对象的版本上，第一项确认归档后没有更换证明输入。核对新版时将作业编号换为其作业号，并复核作业所属提交。

```sh
set -eo pipefail
git diff --exit-code db01d70d815415d7e813c8463c8f9c3cb740b2aa HEAD -- \
  research/capacity 'research/controlled/*.lean' research/controlled/check_lean.sh \
  .github/workflows/lean-proof-check.yml
base=repos/laubeing-droid/legal-capability-distillation
job=163014392503
gh api "$base/actions/jobs/$job" --jq '[.run_id,.head_sha,.conclusion]'
gh api "$base/check-runs/$job/annotations" \
  --jq 'sort_by(.title)[] | select((.title // "") | startswith("Lean axiom audit ")) | .message' \
  | cmp - research/controlled/ci-axioms.txt
sha256sum -c research/controlled/SHA256SUMS
```

## 失败与修订保留

|提交及作业|实际结果|处置|
|---|---|---|
|c33020a [52673526838](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52673526838)|终态单世界质量证明失败|展开候选未失败时的存活位与教师位，补齐布尔分支|
|6bdbef6 [52673817422](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52673817422)|双查询反演未闭合|从两次查询显式恢复第一、第二坐标和第三坐标的差|
|4de368c [52674007061](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52674007061)|取模后的逆运算未证|先证编码小于 8192，再消取模并分离三位|
|5678133 [52674360686](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52674360686)|编译成功，单条注解被截在 4096 字符|未作公理原件。后续按行分段并逐名比对|
|0a97c12 [52674538455](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52674538455)|日志长度、分差、保护、决定及预算机检成功|后续再核首段与增量输出的实际记录位置|
|353b01f [52674669132](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52674669132)|含噪二阶差的自动证明失败|先化简函数应用，使三个位置的拟合值可直接比较|
|db01d70 [52674795019](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52674795019)|全部检查通过|保留上述作业的公理原文与源码版本|

这些失败是证明或取证失败。正文的数学反例另见 §2.6 的切口不相容、§3.3–3.4 的非统一跳变与半格折点、§4 的无效记录及增量成本、§6 的跨门扰动、§8 的未见位、拼接失败与条件分母。

## 独立算术复核

按两侧仿射公式作参照，计算有限域里的两个分支、保护读出、更新收益、13 位往返及三个许可整数扰动。使用 Python 3，保留断言。此处只核数学实例，未调用教师或业务工具。

```sh
python3 -B - <<'PY'
from itertools import product
from collections import Counter
points = range(-8,9)
out = Counter()
packs = set()
for a,b,c in product(points,repeat=3):
    i=a+8+17*(b+8)+289*(c+8)
    assert i < 8192 and (i%17-8,i//17%17-8,i//289-8)==(a,b,c)
    packs.add(i)
    def H(a,b):
        return (a,b) if a<=b else (3*a-2*b,2*b-a)
    u,v=H(a,b)
    h=max(0,a-b)
    dh=max(0,u-v-3*h+c)-h
    y,z=(u+c+2*dh,v-dh) if c else (u,v)
    assert H(a+c,b)==(y,z)
    g=y-z
    assert g == u-v+c+3*dh and 4*z+max(0,g)==4*b
    assert (2*abs(g-(u-v))>1) == bool(c)
    for d in (-1,0,1):
        r,s=H(a+c+d,b)
        assert abs(r-s-g)<=4
        assert abs(g)<=4 or (r-s)*g>0
    out[1+bool(c), 'plus' if g>4 else 'minus' if g < -4 else 'hold']+=1
print(len(packs),sorted(out.items()))
PY
```

实得以下输出。

```text
4913 [((1, 'hold'), 91), ((1, 'minus'), 78), ((1, 'plus'), 120), ((2, 'hold'), 1180), ((2, 'minus'), 1432), ((2, 'plus'), 2012)]
```

## 工程验收仍缺的证据

本阶段只移交数学核验。独立数学验收通过后，工程在隔离研究目录按已定顺序开展。无须交出私人材料、访问令牌或在公共仓存放原始权重。

1. **同一工具教师。** 已查本地 B4 清单、旧动作、部分观测、失败适配器和现有模型目录，未找到与工具任务配套的完整冻结快照。沿 B4 对拍时对应 `Qwen/Qwen3.5-0.8B` 修订 `2fc06364715b967f1860aea9cf38778875588b17`，Apache-2.0，[逐件 SHA-256 和字节数](../../transfer/assets.json)见 `vl.files`。完整本地推理需这九件、已授权运行环境以及可对齐的解码条件。也可在授权宿主保留原件，带回同一冻结教师的可核响应。离线记录只能覆盖已记录条件，不能回答新分叉。NER 权重、旧失败适配器与旧动作菜单都不能补齐此缺口。
2. **成功与失效路径。** 非 NER 原始成功轨迹须能绑定上述教师或另一合法教师的精确版本及使用许可。至少有初态、权限、原始工具契约与参数、调用标识、实回执、变动或失败后同教师的新响应、停止条件、产物与独立验收。需对应的内部信号、输出分数或概率及采集条件，才可区分权重推导和行为逼近。历史 P、G、B4 对应关系见 [TRACES](TRACES.md)。仅有工具侧纠偏不能证明教师纠偏。
3. **独立条件。** 需要冻结的非 NER 留出输入、合法宿主或可复验的真实执行环境与独立验收口径，教师与候选同条件执行。答案和未来回执隔离，分别记录人工规则、无权重基线、原教师与候选的合法路径、失败和资源。[已有交接清单](../../transfer/HANDOFF.md)保留版本细节。新增条件未知的文件名、SHA 和工具版本不推断。
4. **资源与质量。** 原始两段计算共 11 次核心操作，本例局部更新共 15 次。实际加载、峰值、延迟、日志、设备及整案风险必须在同一配置另测。数学界不能批准产品替换。
