# S1 第四轮 · 条件化词表修正与真实文本处置

**禁止用于自动放行。** [研究结果](REPORT.md)　[冻结合同](PROTOCOL.md)　[盲验前锁定](FREEZE.md)　[选型](results/selection.json)　[盲验摘要](results/blind/summary.json)　[原始回执](results/receipts.zip)　[复算日志](results/replay.log)　[人工证据缺口](review/README.md)

以下命令从研究仓根执行。使用与 [前三轮](../ner/README.md) 一致的已授权本地 Python 3.12.14 和 [锁定依赖](../ner/requirements.txt)，Node v24.22.3，系统 python3 -I 可导入 PyYAML 6.0.3。LCA 为只读的 d00f7a3f72add414946a770724993a7ca4ad2f58，完整复算须有真实 LFS 模型。下列路径为实测环境，复算目录必须是仓外新目录。没有联网、发布或替换模型步骤。

```sh
export LCA=/workspace/ner-lab/lca
export PYTHON=/workspace/ner-lab/venv/bin/python3
export PYTHONPATH="$PWD/ner:/workspace/transfer-a/teacher-env/lib/python3.12/site-packages"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2
export BASE=/workspace/ner-lab/r4-audit-new
model="$LCA/models/ner-cn-v3"
sha256sum --quiet -c ner/results/SHA256SUMS
sha256sum --quiet -c ner4/SHA256SUMS
bash ner4/replay.sh "$BASE"
```

复算从系数重建 7 个增量模型和 2 个原对照，重建评测文本，核验归档 110 件数值与回执。从保存的预测复算轻审、严审全体评分与各位置诊断，和已存结果逐字节比较。用 [HOST.md 末尾命令](../ner/HOST.md) 可复算所有开发分歧。回执包含原观测的时钟值，本次复验没有重新计时、重训或再查询盲集。原始观测与评分可用以下命令查看。

```sh
gzip -cd ner4/results/blind/scores.json.gz | "$PYTHON" -m json.tool
gzip -cd ner4/results/blind/cases.json.gz | "$PYTHON" -m json.tool
node ner/check_host.ts
```

### 单独导出入选臂

只需已授权分词三件、研究代码和入选权重。原教师不参与推理。已有 replay 产物位于 "$BASE/sidecar"。以下入口另建一份，输出仅供研究检查。

```sh
"$PYTHON" -B ner/package_s1.py "$model" ner4/results/lex-8 "$BASE/standalone"
```

单段调用 `ner/infer.py:infer_one(model,vocab,text)`，两路径都可指向 standalone。此接口仅给研究候选，Python 偏移投影和真实 LCA 文本处置有差异，不能作为本文宿主评分。实际 LCA 回执走 [predict.py](predict.py)、[project.ts](project.ts)、[action.ts](action.ts)。本轮在原 [候选注入说明](ACTION.md) 的基础上增加两种路径。frame 是单段真实发射，model 是真实分段与二扫，二者均由固定模型计算。注册钩子仅替换研究进程中的分类批次调用，按 LCA 原分词 IDs 走 Python ORT。返回后按原 TS 偏移、拼接、纯度、规则、传播、写回、复扫执行。worker 返回位置标记为外部研究候选。未验证原生 worker 及文件级发布。

### 历史运行配方

以下是初训时的复现配方，供以后在获准的空目录独立核对。当前回执复算不用执行这些步骤。既有开发、盲验均已开封，重新计算只能复现历史，不能充当新验收。

```sh
set -eu
umask 077
run=/workspace/ner-lab/r4-reproduction-new
mkdir "$run" "$run/models" "$run/old" "$run/devrun" "$run/check"
"$PYTHON" -B ner4/collect.py "$model" "$run/data"
for a in tune rows; do
  "$PYTHON" -B ner/package_s1.py "$model" "ner/results/$a" "$run/old/$a"
done
for a in pilot natural free lex shuffled long wide; do
  style=$a
  n=3
  if [ "$a" = pilot ]; then style=lex; n=1; fi
  "$PYTHON" -B ner4/fit.py "$model" "$run/data" "$run/$a" "$style" "$n"
  "$PYTHON" -B ner4/models.py "$model" "$run/$a" "$run/models"
done
for s in dev blind; do
  "$PYTHON" -B ner4/assessment.py build "$s" --out "$run/$s"
done
for a in rules teacher tune rows pilot-{2,5,8} natural-{2,5,12} {free,lex,shuffled,long,wide}-{2,5,8}; do
  "$PYTHON" -B ner4/predict.py "$model" "$run" "$a" dev "$run/devrun/$a" 1 light
done
"$PYTHON" -B ner4/judge.py "$model" "$run" dev devrun "$run/check/dev" light
cmp "$run/check/selection.json" ner4/results/selection.json
PYTHON="$PYTHON" bash ner4/measure.sh "$run"
"$PYTHON" -B ner4/judge.py "$model" "$run" blind blindrun "$run/check/blind" light
"$PYTHON" -B ner4/judge.py "$model" "$run" blind strictrun "$run/check/strict" strict
```

原始采集数组在仓外授权工作目录 /workspace/ner-lab/r4/data。训练生成器、分数摘要、各次参数摘要、学习记录和原始评测信号在仓内。附加的 overlap.py 只在旧档齐备的原工作目录核查跨轮训练交叉，需要原训练输入归档。其结果和脚本已保存，不是离线重建依赖。所有脚本均须在相应版本与合法权限内运行。训练时间、实际模版数和素材分布以脚本、逐批收据为准。

原 d7539f1 的校验清单另存 [SHA256SUMS.d7539f1](results/SHA256SUMS.d7539f1)。旧目录仅针对业主新增单实词回归修改 check_host.ts、HOST.md 与其两行当前摘要，旧模型和旧成绩保持原字节。
