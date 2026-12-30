# S1 单段接入核验

本条回执验证一个已存合成开发探针的输出能经 LCA 原生分词、S1 的 TS 解码和 LCA 原生候选投影往返。没有运行新模型、训练、打开留出或修改 LCA。没有计入模型准确率。

## 复算

在研究仓根目录，使用 Node v24.22.3 内置类型擦除执行。LCA 只读检出固定在 `d00f7a3f72add414946a770724993a7ca4ad2f58`。脚本校验两个上游 TS 文件、词表、配置、manifest、已存探针和本轮解码器的 SHA-256，失败只报阶段。

```sh
LCA=/workspace/ner-lab/lca node ner/check_host.ts
```

本次标准输出如下。

```json
{"node":"v24.22.3","probe":[1,30,7],"argmaxAgreement":30,"candidates":3,"acrossWhitespace":3,"structuralBatch":[6,30,7],"blankCandidates":0,"nativeCropReviews":3,"illegalI":0,"rejected":7}
```

| 文件 | SHA-256 |
|---|---|
| ner/check_host.ts | f075ce6ed06c4fbf18c4153b7b8eb2366e99ddd70a882fdb362f16e41b98e75a |
| ner/viterbi.ts | 88951c02d798434cb0c6f4c450215fb1aa3188c8d5609e8c8c0a2bcc5c188872 |
| ner/results/probe.json | 9ede897a897d5f8ff0ba02c62c9bc4aabd481ac6269e5f44da911750a05d571e |

## 检查范围

- 只读取探针中 CPU 教师已存的 30×7 个原始分数。逐项核查有限且可由 FP32 精确表示。依原词表与探针 ID 还原合成句，摘要与 `teacher.py` 的 28 字原句相同。原生 `BertWordPieceTokenizer.encode` 复算 30 个 ID 含首尾，全部一致。温度取 1。原句上 `batchS1` 与所存 argmax 在全部 30 个位置相同。原生 `decodeOffsetSpans` 投影得到 3 个候选，分差和熵均有限。
- 字间插入空格、CRLF、制表符后先断言 ID 不变。再按同一输出复验，3 个候选的 UTF-16 半开起止均精确覆盖内部空白，类型、最低分差和最高熵不变。这只检查单段中的位置回映。
- 6 行批次是结构测试。原句、空白变体、纯空白及 3 个从不同类别 I 起始的原句后缀共用已有分数或相应切片，补齐尾部不参与解码。纯空白产生 0 个候选。3 个后缀在原生 argmax 投影时均触发孤 I 强审。经 S1 约束后全部行非法 I 为 0。这些切片没有重新送教师，不代表新输入的真实推理。非法 I 消失也不说明风险消失。
- 7 个无效接口输入都被拒绝，覆盖输出秩、类别数、数据长度、批量行数、掩码长度、非零段号和零温度。

## 接入限制

LCA 的 `classifyBatch` 在内部读取 `session.run` 输出后直接取 argmax。接学生需要在原始 FP32 输出仍可见时调用 `batchS1(logits, encodedRows, tau)`，每行使用补齐前的真实长度。把返回的 `labels`、`margins`、`entropies` 连同原分词的 `tokens`、`pieceOffsets` 交给 `decodeOffsetSpans`。分差和熵描述逐词发射分布，不能解读为整条最优路径的置信度。约束会改变孤 I 的原有强审信号，部署前必须单独保留并复核这些分歧，不能据此撤销人审。

只调用了 LCA 两个原生 TS 模块。Node 版本低于上游完整包声明的 26。本次没有执行学生 ONNX 或原生 worker，未验证分段、跨页拼接、规则融合、复核流程、速度及端到端脱敏。

## 09:00 续工补验

上文的测试文件摘要及输出对应 d7539f1，历史记录保留。新测试只在原 check_host.ts 增加一条单实词回归。初次只传单行被最小长度检查拒绝，补齐真实输入契约的 CLS、SEP 后通过，二者不计入观察。原解码器 SHA 未变。见 [测试输出](../ner4/results/host-check.json)。

对 τ=1、发射 [1,1.001,12,−10,−10,−10,−10]，行最高 I-PER 在句首不合法。回溯选 B-PER，和次优合法路径 O 的分差为 0.001。回传的 0.999949862 分差和 0.000206092 归一化熵属于**无约束的行分布**，不能解作所选标签或路径的置信度。两项均不得单独免除人审，也不能把这个合成反例计作真实泄漏。若涉及原始与最终标签分歧，保留原始判读及复核需要，当前接线没有保证沿途都能传递该标志。

[第四轮开发集逐模型统计](../ner4/results/dev/disagreement.json) 仅取单段直接推理的一份原始输出，不含两端特殊位，不重复计分段和二扫。lex-8 共 16/910 个位置改变，涉及 9/24 段，其中 2 个位置被改判 O。tune 为 19/910，rows 为 22/910。该值是解码分歧数，不能视为纠对数或错处数。没有重训或更改约束、选型、验收标准。复算时从原仓根目录使用第四轮环境及现有开发回执。

```sh
PYTHONPATH=ner:$PYTHONPATH "$PYTHON" -B - "$BASE" "$LCA/models/ner-cn-v3" <<'PY'
from pathlib import Path
import gzip,json,hashlib,sys
import numpy as np
from codec import Codec
from infer import vit
from teacher import sha,require
base,model=map(Path,sys.argv[1:])
tok=Codec(model/'vocab.txt')
raw=base/'dev/inputs.jsonl'
require(sha(raw)=='29fdc82cb5ac42ff79ece45651b41e1377d6f672c80203a63c100420d2790dfe','dev')
docs=[json.loads(x) for x in raw.read_text().splitlines()]
meta=json.loads(gzip.decompress(Path('ner4/results/dev/costs.json.gz').read_bytes()))
out={}
for a,c in sorted(meta.items()):
    if a in ('rules','teacher'):
        continue
    p=base/'devrun'/a
    require(sha(p/'raw.npz')==c['raw'] and c['inputs']==sha(raw),'logits')
    with np.load(p/'raw.npz',allow_pickle=False) as z:
        seq=np.split(z['direct'],np.cumsum(z['direct_sizes'])[:-1])
    batch=[dict(id=d['id'],ids=tok.encode(d['text'])[0],z=r.tolist(),tau=c['tau'])
           for d,r in zip(docs,seq,strict=True)]
    selected=vit(batch)
    changes=[np.flatnonzero(r[1:-1].argmax(-1)!=s[1:-1])+1 for r,s in zip(seq,selected,strict=True)]
    if sha(p/'trace.jsonl')==c['trace']:
        traces=[json.loads(x) for x in (p/'trace.jsonl').read_text().splitlines()]
        require([x.tolist() for x in changes]==[t['direct']['diff'] for t in traces],'diff')
    n=sum(len(x) for x in changes)
    out[a]=dict(tokens=c['direct_tokens'],changes=n,docs=sum(bool(len(x)) for x in changes),
                to_O=sum(int(s[j]==0) for s,x in zip(selected,changes,strict=True) for j in x))
print(json.dumps(out,sort_keys=True,indent=2))
PY
```
