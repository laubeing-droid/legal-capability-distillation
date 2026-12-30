# 第四轮独立合成验收

开发集和盲验集分别封存。每段独立撰写，均为虚构，使用三类文书中的普通场景及有意增加边界难度的场景。作者在构造时标注，尚无第二位法律人员复核。人工设定的自然与挑战比例不代表现实分布。两组不可合并为盲验成绩。

| 集合 | 自然 | 挑战 | 判决、合同、函件各 | 无目标 | PER | ORG | address | mask | keep |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| dev | 16 | 8 | 8 | 4 | 19 | 12 | 4 | 31 | 4 |
| blind | 45 | 15 | 20 | 9 | 49 | 27 | 12 | 79 | 9 |

`inputs.jsonl` 只给 id 和 text。验收端按 id 关联 `holdout.jsonl` 的 group 及 entities。各位置均为原文 Unicode 码位，零起点、右开。姓名不含称谓，机构的明确简称单列每次提及，详细地址不嵌套拆分。换行占一个码位，实体内折行不断开。相邻实体各起一个 B。同形常用词按语境处理。涉及其他字段的语段只使用字段名称或背景，不植入可供其他类别识别的实际号码。

## 处置标签

依据 LCA 检出 d00f7a3f72add414946a770724993a7ca4ad2f58 的 `packages/engine/rules/cn-canon-v1.yaml` 第 157–289、311–317 行及 `packages/engine/src/rules/engine.ts` 第 282–295 行、`packages/engine/src/engine.ts` 第 423–451 行。职业身份明确的法官、书记员、律师以及具名法院、公权机关和律师事务所标 keep。其余本组个人、详细地址、企业、学校、医院及银行等标 mask。这里 mask 是二元验收中应保护原串的目标，合并了生产配置中的替换和遮蔽。对所有实体都检查识别边界，包括 keep。实际处置另验，不能用模型识别代替规则路由或最终授权。

## 复验

在研究仓根目录执行。默认目录为 `/workspace/ner-lab/r4/dev` 和 `/workspace/ner-lab/r4/blind`。构建拒绝覆盖，独立重建请对每组使用新的仓外目录。

```sh
python3 -B ner4/assessment.py dedup dev
python3 -B ner4/assessment.py verify dev
python3 -B ner4/assessment.py dedup blind
python3 -B ner4/assessment.py verify blind
python3 -B ner4/assessment.py build blind --out /workspace/ner-lab/r4/recheck-blind
python3 -B ner4/assessment.py verify blind --out /workspace/ner-lab/r4/recheck-blind
```

脚本固定两组各三份文件的 SHA-256，重新生成并逐字节核验。独立检查从输出区间、类型和动作还原手工标记，84 段、123 处均一致。核重入口只加载已钉的三轮合成生成器与合成评测源，比较 NFKC、大小写折叠及去空白后的全文、隐去实体的全文和完整实体池。开发组内 276 对、盲验组内 1770 对、组间 1440 对，分别与旧 134 篇交叉 3216 和 8040 对，均无冲突。该检查不排除语义相近，未访问训练内容，跨训练集交叉须由独立验收端另核。

训练端不得加载生成器或两组文件。开发端只见 dev。全部策略和验收程序冻结后再由推理端读取盲验输入，验收端单独使用金标。输出权限不构成同账户隔离。不得凭合成结果宣布真实案件安全。
