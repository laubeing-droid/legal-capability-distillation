# 需人工裁定的最小训练材料

[pending.jsonl](pending.jsonl) 共 18 段，约一千字，全部出自本轮既有的合成**训练**查询。没有真实客户、家机案件、盲验和 v42 原文。教师已在这些段上给过训练分数，不能作为独立验收。没有预填标签。签核只解决一小批争议点的监督方向，不能支撑 3% 通过承诺。未经明确授权和独立复核，不并入后续训练。

请熟悉 LCA 的法律人员在副本上独立审读，保留 id、sha256、text 原样。在每条记录填入以下内容。

- entities 为按原文顺序排列的数组。每项含 start、end、label、action。位置从 0 开始，按 Unicode 码位计，左闭右开。折行保留换行，连续两个实体分开标。label 取 PER、ORG 或 address。出现简称时分别标每处。action 取 mask 或 keep。职业角色和公权机构的识别与处置分开。
- 无目标填空数组。不能判断的保留 null 和 reviewed=false，可加 note 说明争议。确认过整段才填 reviewed=true。歧义若涉及保留范围，请标明执行的规则版本。
- 仅在私有渠道交回签核副本及审阅角色、日期、允许用途。无需个人姓名、客户材料、账号或令牌。未授权语料不得混入。

三批各按三个来源组、普通与困难两个分层取一段，每层选教师最小逐词前两位间距最小者，同分取较早的训练序号。分差只作定位，不能代替正确性。以下命令从仓根的既有训练采集回放名单，不涉及推理。四位编号是 material.queries 的全局零起序号。困难层使用共用片段池，来源组不保证法律文书完整体裁。

```sh
PYTHONPATH=ner4:ner:$PYTHONPATH "$PYTHON" -B - "$BASE/data" <<'PY' | sha256sum
import json,sys,hashlib,random
from pathlib import Path
from material import queries,families
from teacher import load,require,sha
import numpy as np
data=Path(sys.argv[1])
choices=list(queries())
picked=[]
for j in range(3):
    p=data/(str(j)+'.npz')
    m=load(Path('ner4/results/data')/(str(j)+'.json'))
    require(sha(p)==m['sha256'],'capture')
    with np.load(p,allow_pickle=False) as r:
        z=np.split(r['scores'],r['sizes'].cumsum()[:-1])
    for kind in families:
        for hard in (False,True):
            pool=[i for i in range(1024) if choices[1024*j+i][:2]==(kind,hard)]
            def ambiguity(i):
                top=np.sort(z[i][1:-1],axis=1)
                return float((top[:,-1]-top[:,-2]).min()),i
            i=min(pool,key=ambiguity)
            h=1024*j+i
            text=choices[h][2]
            picked.append(dict(id='train-%04d'%h,sha256=hashlib.sha256(text.encode()).hexdigest(),
                         text=text,entities=None,reviewed=False))
rng=random.Random(5079)
rng.shuffle(picked)
for item in picked:
    print(json.dumps(item,ensure_ascii=False,separators=(',',':')))
PY
```

名单 SHA-256 为 `da29082f3b426fc1700848d290f2b21e380b8cf362cbb6a9475694b187d88193`。

另需在家机核对《20261129_字段宇宙-v2.md》§10–§20 及 O1–O5、《字段宇宙计频/计频报告.md》的计数单位、文书分层、各类频数汇总和适用版本。仅需无原文的条目及汇总。它们影响自然比例与范围定义，不给出 NER 答案。后续真实效果必须在本机独立保留的已授权材料上另验，按审核结论回传汇总，不能回填已开封的四套题。
