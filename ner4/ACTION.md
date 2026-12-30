# S1 对拍的文本处置入口

复用只读 LCA `d00f7a3f72add414946a770724993a7ca4ad2f58`。研究程序只收已算好的三类 NER 候选，运行实际的文本处置栈。探针为合成输入，未取留出、模型或任何新预测。未写入 LCA。

## 常驻调用

在研究仓根目录运行。可用 `LCA` 指向同提交的其他只读检出。Node v24.22.3 直接擦除 TS 类型，低于原包声明的 Node 26。此环境没有 npm 的 yaml，只在原 `canon.ts` 导入这个包时用本机 Python 3.12 和 PyYAML 6.0.3 安全解析。28 件依赖的有序摘要、YAML 解码摘要及 88 个类别、94 条规则的数量在启动时校验。没有下载、独立改写规则或调用客户案件。

```sh
node ner4/action.ts
node ner4/action.ts --strict
node ner4/action.ts --partial
```

每次选择其中一个命令。每行输入一个 JSON 对象和换行，依次收取一行结果。用无业务含义的整数或字符串作 `id`，`text` 为待评估的合成文本，`entities` 为数组，可为空。每个元素含原文半开码位 `start,end`、`label`（PER、ORG、address）、最低逐词 margin `score`、最高逐词归一化熵 `entropy` 和可选布尔值 `reviewRequired`。输入输出坐标均用 Python 码位，传给宿主时换成 UTF-16 单元。进程逐条串行消费。失败返回非零，不接受不完整批次。研究记录禁止另存原文、替换码和映射表。

默认对应 `createEngine` API 的 alias 轻档。结构化与语义规则按原开关和原优先级仲裁，规则保护的角色、日期、金额可保留。胜出的未获资格的模型片段走 `defaultMasked`，轻档 alias 中实际全遮。`--strict` 传入原 `strictReview:true`，当前引擎仍会渲染私有草稿，并给犹豫模型片段加复核标志。`--partial` 是原 CLI 的默认外观，保留部分首尾字符，可叠加严审。外观选择与复核策略相互独立。

- `masked` 是实际写回的半开区间，包括代号替换。对每个非 keep 回执取实际代号或原 `renderMask` 的输出，调用原 `physicalEdits` 排除保留的制表符和换行等间隙，跳过不变片段。partial 额外剔除可见的相同首尾。代号与全遮按物理片段计，片段中偶然同字不再逐字对齐。最后以 `applyReplacements` 重建全文并与实际结果逐字及 SHA-256 核对。与真值比较时按区间并集统计，避免将未改写的回执边界直接算作遮盖。
- `actions` 投影回执的逻辑边界、处置动作、来源、类别、复核位。`spanReview` 是任一获胜片段标记需审，`spanReviews` 为其数量。`defaultMasked`、`confirmed`、`propagated` 分别按回执来源计数。`protectedKeeps` 只数保留的 court_actor、name、org_law_firm。是否漏遮、误遮必须另用独立标注核对。
- `verify`、`gates` 来自 `verifyDelivery` 的规则与账本复扫、写回一致性、金额和日期保持校验。`delivery`、`reasons` 取自 `assessDelivery`。`review` 表示不能自动放行，包含 review_required 和 blocked。后者系校验阻断，需先排障。这里没有独立异构语义验证器，所以即使没有候选也会要求审核。比较严审负担应另看 `spanReview` 和 `spanReviews`。
- `ms` 是同进程单条 `scrubText` 加 `assessDelivery` 的墙钟耗时。含规则、候选冲突、同写法传播、动作、每条独立的内存账本、渲染与宿主验证。不含启动、候选推理、码位转换、适配器再次重建和 JSON I/O。首条可能含正则编译等冷启动开销。

## 栈与验收边界

仅在隔离的研究进程中将 `NerWorkerClient.prototype.infer` 绑定到当前这条输入，一次性消费后清空。只传入外部候选标记，不冒认 vault、master、模型发行号或模型摘要。原 `src/engine.ts` 的 `createEngine().scrubText` 自行调用 `runRules`、`mergeRuleAndNerSpans`、`arbitratePrioritySpans`、角色保护、同写法传播、`actionForDetection`、代号表、文本写回、复扫。没有使用审签计划绕过检测。未提供合格的逐类置信标定，`src/priority.ts` 要求摘要匹配、每类确认至少 299、零错和精度下界等条件。单有低熵或已校准温度不会变成 `modelConfirmed`。

已算候选从原 worker 返回边界注入。没有实际加载模型、分段推理、复扫窗口、续行拼接、纯度筛选、跨页、工作簿、领域路由专项、交互签批或文件发布。只验证固定文本文档动作层，不能替代方案 §0.1 的终锚和 §5 的 v42 双报告、独立自然比例误遮、学生资格标定、端到端时延及生产资格。

## 离线结构自验

下列 10 个探针沿三档重复使用。只验证接线，不计作三批独立样本。观察 alias 轻档、alias 严审、partial 轻档各有 3、6、3 条触发片段复核，实际改写 31、31、18 个码位。三档每档 10 条最终均为 review_required。CRLF 未计入改写，金额与书记员规则赢过冲突候选，同一写法的后续出现被真实传播。

```sh
python3 -B - <<'PY'
import json, subprocess
def c(a,b,kind="PER",review=False):
    return dict(start=a,end=b,label=kind,score=.9,entropy=.01,reviewRequired=review)
rows = [
    ("",[]),("🌿甲乙。",[c(1,3)]),("🌿甲乙。",[c(1,3,review=True)]),
    ("甲乙\r\n丙丁。",[c(0,6,"ORG")]),("书记员：甲乙。",[c(4,6)]),
    ("姓名：甲乙。",[]),("甲乙丙。甲乙丙。",[c(0,3)]),
    ("甲乙丙丁。",[c(0,4,"address")]),("金额：100元。",[c(3,7,"ORG")]),
    ("电话：138"+"0"*8+"。",[])]
wire = "".join(json.dumps(dict(id=i,text=t,entities=e))+"\n" for i,(t,e) in enumerate(rows)).encode()
for flags, expected in [([], (3,31)),(["--strict"], (6,31)),(["--partial"], (3,18))]:
    p = subprocess.run(["node","ner4/action.ts",*flags],input=wire,capture_output=True)
    assert p.returncode == 0 and not p.stderr
    out = list(map(json.loads,p.stdout.splitlines()))
    assert [r["id"] for r in out] == list(range(10))
    assert all(r["delivery"]=="review_required" and r["review"] for r in out)
    assert out[3]["masked"] == [[0,2],[4,6]]
    assert out[4]["protectedKeeps"] == 1 and not out[4]["masked"] and not out[8]["masked"]
    assert out[6]["propagated"] == 1
    totals = sum(r["spanReview"] for r in out), sum(b-a for r in out for a,b in r["masked"])
    assert totals == expected
    print(flags, totals)
PY
```
