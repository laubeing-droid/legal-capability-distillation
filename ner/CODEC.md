# LCA 分词与 BIO 单段对拍

只读源为 `legal-cn-anonymizer` 的 `d00f7a3f72add414946a770724993a7ca4ad2f58`。此处检验模型输入与单段候选范围。没有加载案件、训练集、评测集或教师权重。

## 接口与边界

- `ids, offsets = Codec(vocab_path).encode(text)` 与 LCA `BertWordPieceTokenizer` 默认选项一致。保留行号作为 ID，先识别五种大写特殊标记。逐字符小写、NFD、去 Mn，控制字符除空白外跳过。WordPiece 贪心最长匹配，整词未命中才用 100 UTF-16 单元限长，任何未匹配后缀使整词退回 UNK。原文未改写。自动加首尾标记，偏移均为 `(0, 0)`。默认返回所有词元。传 `max_length=n` 才执行 TS 的右截断，n 含首尾。模型分段、512 位置上限校验、配置值 256、批内补齐由调用方处理。
- `decode(labels, offsets)` 接受去掉批内 padding、仍含首尾的等长标签序列。返回 `start, end, label` 三字段供边界评测，坐标为 Python 字符索引半开区间。TS 用 UTF-16，不能直接混用。数字标签依次为 O、B-PER、I-PER、B-ORG、I-ORG、B-address、I-address。同类 I 延伸到当前词元末尾，包含中间的空格和折行。B 总是另起，O 终止。孤立或换类的 I 另起候选，`with_review=True` 时附 TS 的 `reviewRequired: true`。三字段投影不保留复核义务，不能拿它直接放行。
- 对齐的是 `inference.ts` 的 `decodeOffsetSpans`，不使用 `decodeSpans`。正文中的字面 CLS 和 SEP 在 TS 仍有真实偏移，解码时跳过且不打断当前片段。Python 用元组子类保留这个标记，偏移数值不变。若转成数组、另建元组或经 JSON 往返，请传 `decode(labels, offsets, token_ids=ids)` 区分，按该词表 101、102 处理。
- 不涉及置信度、页缝拼接、重叠合并、净度过滤、词典和其他业务规则。未实现非默认的分词选项。无权重验证与数据集读取逻辑。跨分段折行、同名消歧与隐私漏误须另验。

## 已复核结果和反例

Python 3.12.14（Unicode 15.0）与 Node 24.22.3（Unicode 17.0）。源仓声明 engine 要求 Node 26 以上，本次只导入了可运行的两个 TS 模块，不是完整宿主验收。

| 项目 | 实测结果 |
| --- | --- |
| 既有夹具与 TS、Python 三方 | 23/23 行，含首尾共 157 个位置，ID 和换算后偏移相同 |
| 补充合成输入 | 11 种输入分别按长度上限 4096、2、4 对拍，33/33 行相同 |
| 解码 | 3 种四词元输入各穷举 7⁴ 种标签，7,203/7,203 组一致，包括空格、换行、正文中特殊标记和非 BMP 坐标 |
| 孤 I 强审 | 上述组合中共出现 9,702 个需强审候选，强审标记与范围均一致，含偏移经 JSON 往返并补回 ID 的路径 |
| 版本探针 | 额外 1 行失败。U+0897 在 Unicode 16 才归为 Mn。Node 去掉它，Python 保留，导致分词不一致。合计对拍 57 行，56 行一致 |

版本差异未在本轮消除。不能据此声称任意字符的全量等价，含新增 Unicode 字符的语料要在目标运行时复核。标签穷举只测解码语义，不代表 7,203 个独立文档，也不说明任一模型识别正确。

## 对拍复算

在研究仓根目录执行下列代码。只使用 Python 标准库与 Node 内置 TypeScript 支持。先核实原文件摘要，Node 直接导入两个源文件，无包安装，无模型推理。原文与标签序列不写日志或文件。仅对本节合成测试、源仓测试夹具运行。

```sh
python3 -B - <<'PY'
import hashlib, itertools, json, os, subprocess
from pathlib import Path
from ner.codec import Codec, LABELS, decode

root = Path(os.environ.get("LCA", "/workspace/ner-lab/lca")).resolve()
base = root / "packages/engine"
model = root / "models/ner-cn-v3"
fixture = base / "test/fixtures/primary-tokenizer-reference.json"
for path, sha in [
    (base / "src/ner/inference.ts", "c7e74ccacf15250be9b2a7c274ad6a0b2837755a8bf9e151a84cf808377ad6cd"),
    (base / "src/ner/tokenizer.ts", "dabd094ee2182a19a99640547810f7ad661d97cf3c825547e25a51e12a2aee8a"),
    (fixture, "9d0a12b5a67f885d3aaf239ea369ed53073c74347cfb781cd5361e181e0be4b8"),
    (model / "vocab.txt", "45bbac6b341c319adc98a532532882e91a9cefc0329aa57bac9ae761c27b291c"),
    (model / "config.json", "374e4c6ef295a02cdbde90b7c9e94fd27c517899f17f261d6a589bb4726d51b4"),
]:
    if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
        raise SystemExit("source mismatch")
ref = json.loads(fixture.read_bytes())["cases"]
codec = Codec(model / "vocab.txt")
probes = ["甲 乙\n丙丁", "甲[CLS]乙[SEP]丙丁", "甲𠀀乙丁",
          "A\x00b\u200dCd\ufffdE", "Æ ö İ o\u0308", "A" * 100, "A" * 101,
          "𠀀𠀁ＡＢ１２", "[PAD][UNK][MASK]", "", "甲\u3000乙\t丙\r\n丁"]
rows = [[c["text"], 4096] for c in ref] + [[s, 4096] for s in probes]
rows += [[s, n] for s in probes for n in (2, 4)]
# Unicode 16 added an Mn character unknown to Python's Unicode 15 tables.
rows += [["a\u0897b", 4096]]
tests = []
for r in range(len(ref), len(ref) + 3):
    ids, _ = codec.encode(rows[r][0])
    for seq in itertools.product(range(7), repeat=4):
        it = iter(seq)
        tests.append([r, [6 if tid in (101,102) else next(it) for tid in ids]])
js = """
import {readFileSync} from 'node:fs'
import {BertWordPieceTokenizer} from './src/ner/tokenizer.ts'
import {decodeOffsetSpans} from './src/ner/inference.ts'
const [rows,tests] = JSON.parse(readFileSync(0, 'utf8'))
const vocab = '../../models/ner-cn-v3/'
const names = JSON.parse(readFileSync(vocab+'config.json','utf8')).id2label
const codec = new BertWordPieceTokenizer(vocab+'vocab.txt')
const enc = rows.map(([s,n]) => codec.encode(s,n))
const spans = tests.map(([i,ids]) => decodeOffsetSpans(enc[i].tokens,
    ids.map(t => names[t]), enc[i].pieceOffsets))
process.stdout.write(JSON.stringify([enc,spans]))
"""
r = subprocess.run(["node","--input-type=module","-e",js], cwd=base,
                   input=json.dumps([rows,tests]).encode(), capture_output=True)
if r.returncode:
    raise SystemExit("TS oracle failed")
encoded, spans = json.loads(r.stdout)
def cp(s):
    result = {0: 0}
    u16 = 0
    for i, ch in enumerate(s):
        u16 += 1 + (ord(ch) > 65535)
        result[u16] = i + 1
    return result
if not __debug__:
    raise SystemExit("assertions required")
assert tuple(json.loads((model/'config.json').read_bytes())['id2label'].values()) == LABELS
assert len(encoded) == len(rows) and len(spans) == len(tests)
count = 0
for k, (s, n) in enumerate(rows):
    ids, offsets = codec.encode(s, n)
    ts = encoded[k]
    cv = cp(s)
    same = ids == ts['inputIds'] and offsets == [(cv[a],cv[b]) for a,b in ts['pieceOffsets']]
    if k == len(rows)-1:
        print('Unicode extension mismatch', int(not same))
        continue
    assert same
    if k < len(ref):
        assert ts['inputIds'] == ref[k]['inputIds'] and ts['pieceOffsets'] == ref[k]['fastOffsets']
        count += len(ids)
reviews = 0
for (i, y), gold in zip(tests, spans):
    s, n = rows[i]
    ids, off = codec.encode(s,n)
    cv = cp(s)
    for d in gold:
        d.update(start=cv[d['start']], end=cv[d['end']])
        reviews += int(d.get('reviewRequired', False))
    assert decode(y, off, with_review=True) == gold
    assert decode(y, json.loads(json.dumps(off)), with_review=True, token_ids=ids) == gold
    assert decode(y, off) == [{k:v for k,v in d.items() if k!='reviewRequired'} for d in gold]
print(dict(fixture=len(ref), positions=count, extra=len(rows)-1-len(ref),
           bio=len(tests), orphan_mentions=reviews))
PY
```
