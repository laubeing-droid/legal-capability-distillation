"""Aggregate-only R4 separation audit. No inference, metrics, or fit.

PYTHONPATH=/workspace/transfer-a/teacher-env/lib/python3.12/site-packages:/workspace/legal-capability-distillation/ner /workspace/ner-lab/venv/bin/python3 -B ner4/overlap.py
"""
import hashlib
import json
import sys
import unicodedata
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

import numpy as np
import assessment
import material
import evaluate
import row_data
import gold
import distill_inputs
import context_data
from codec import Codec

HERE = Path(__file__).resolve().parent
ROOT = Path("/workspace/ner-lab")
VOCAB = ROOT / "lca/models/ner-cn-v3"
RESULT = HERE / "results/overlap.json"
TRAIN = ("silver", "TRAIN", "context", "rows", "batch0", "batch1", "batch2")
OTHER = ("dev", "DEV", "CAL")


def require(ok):
    if not ok:
        raise ValueError("integrity check failed")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def norm(text):
    return evaluate.compact(unicodedata.normalize("NFKC", text))


def inputs():
    # Reconstruct the legacy pool and verify its definition before stronger normalization.
    legacy = evaluate.pool(True)
    texts = {"silver": list(distill_inputs.generate(20261230, 4096, distill_inputs.PATTERNS)),
             "dev": list(distill_inputs.generate(9084, 192, distill_inputs.DEV)),
             "context": list(context_data.generate())}
    annotated = {}
    for name in ("TRAIN", "DEV", "CAL"):
        rows = list(gold.annotated(getattr(gold, name)))
        texts[name] = [s for s, _ in rows]
        annotated[name] = {norm(s[a:b]) for s, spans in rows for a, b, _ in spans}
    require(legacy == {k: set(map(evaluate.compact, v)) for k, v in texts.items()})
    # Only the historical generator's occupancy check uses frozen tune coefficients.
    texts["rows"], _ = row_data.generate(VOCAB)
    r4 = [s for _, _, s in material.queries()]
    require(len(r4) == 3072)
    for i in range(3):
        texts[f"batch{i}"] = r4[1024*i:1024*(i+1)]

    # Verify all reconstructed queries against the archived input tensors.
    # No accesses to scores or teacher sessions.
    codec = Codec(VOCAB / "vocab.txt")
    sources = {}
    for name, docs in texts.items():
        src = dict(documents=len(docs), normalized_unique=len(set(map(norm, docs))),
                   queries_sha256=sha(b"\0".join(s.encode() for s in docs)))
        sources[name] = src
        if name in annotated:
            src["distinct_labeled_surfaces"] = len(annotated[name])
            continue
        if name.startswith("batch"):
            folder, stem = ROOT / "r4/data", name[-1]
            meta = json.loads((folder / (stem + ".json")).read_bytes())
            require(meta["source"] == sha(Path(material.__file__).read_bytes()))
            require(meta["queries"] == src["queries_sha256"])
        else:
            dirname, module = {"rows": ("rows-data", row_data), "context": ("extra", context_data),
                               "dev": ("data", distill_inputs), "silver": ("data", distill_inputs)}[name]
            folder, stem = ROOT / dirname, name
            rec = json.loads((folder / "measure.json").read_bytes())
            require(rec.get("source", rec.get("generator")) == sha(Path(module.__file__).read_bytes()))
            meta = rec["data"][name]
        path = folder / (stem + ".npz")
        require(meta["sha256"] == sha(path.read_bytes()) and meta["rows"] == len(docs))
        encoded = [codec.encode(d) for d in docs]
        with np.load(path, allow_pickle=False) as archive:
            require(np.array_equal(archive["ids"], np.concatenate([x for x, _ in encoded])))
            require(np.array_equal(archive["sizes"], [len(x) for x, _ in encoded]))
            require(np.array_equal(archive["offsets"], np.concatenate([x for _, x in encoded])))
        src.update(input_ids_sizes_offsets_verified=True, archive_sha256=meta["sha256"])
    return texts, sources, annotated


def read_holdout(split):
    folder = ROOT / "r4" / split
    assessment.verify(split, folder, False)
    rows = [json.loads(line) for line in (folder / "holdout.jsonl").read_bytes().splitlines()]
    projected = [json.loads(line) for line in (folder / "inputs.jsonl").read_bytes().splitlines()]
    require(projected == [dict(id=r["id"], text=r["text"]) for r in rows])
    return rows


def summarize(rows, corpus, labeled):
    # Mention-level and document-level denominators are distinct. A substring
    # in an unannotated query is not a proven match of identity or label.
    targets = [(i, e["label"], norm(r["text"][e["start"]:e["end"]]))
               for i, r in enumerate(rows) for e in r["entities"]]
    docs = list(map(norm, corpus))
    keys = {s for _, _, s in targets}
    hits = {s for s in keys if any(s in d for d in docs)}
    found = [(i, t, s) for i, t, s in targets if s in hits]
    old = set(map(evaluate.compact, corpus))
    full = set(docs)
    gramindex = defaultdict(list)
    sizes = []
    for i, text in enumerate(docs):
        grams = evaluate.ngrams(text)
        sizes.append(len(grams))
        for gram in grams:
            gramindex[gram].append(i)
    nearest = 0.0
    for row in rows:
        grams = evaluate.ngrams(norm(row["text"]))
        counts = Counter(i for g in grams for i in gramindex.get(g, ()))
        for i, value in counts.items():
            nearest = max(nearest, value / (sizes[i] + len(grams) - value))
    m = [norm(r["text"]) for r in rows]
    return dict(compact_exact_documents=sum(evaluate.compact(r["text"]) in old for r in rows),
                nfkc_exact_documents=sum(t in full for t in m),
                holdout_document_inside_source=sum(any(t in d for d in docs) for t in m),
                source_document_inside_holdout=sum(any(d in t for d in docs) for t in m),
                max_5gram_jaccard=round(nearest, 8),
                gold_literal_distinct=len(keys & labeled),
                gold_literal_mentions=sum(s in labeled for _, _, s in targets),
                source_substring_distinct=len(hits), source_substring_mentions=len(found),
                source_substring_by_label=Counter(t for _, t, _ in found),
                source_substring_documents=len({i for i, _, _ in found}))


def main():
    texts, sources, annotated = inputs()
    require(set(texts) == set(TRAIN + OTHER))
    sets = {k: set(map(norm, v)) for k, v in texts.items()}
    collisions = {a + "/" + b: len(sets[a] & sets[b]) for a, b in combinations(sets, 2) if sets[a] & sets[b]}
    report = dict(
        script_sha256=sha(Path(__file__).read_bytes()), assessment_sha256=sha(Path(assessment.__file__).read_bytes()),
        normalization="NFKC, remove whitespace, casefold. compact omits NFKC.",
        training_pools=TRAIN, earlier_dev_and_calibration=OTHER, source_documents=sum(map(len, texts.values())),
        source_cross_pool_full_overlap=collisions, sources=sources,
        scope="Union of eligible material. Substring hits may be ordinary language. Only TRAIN, DEV and CAL have independent source span labels.",
        checks={})
    for split in ("dev", "blind"):
        rows = read_holdout(split)
        mentions = [norm(r["text"][e["start"]:e["end"]]) for r in rows for e in r["entities"]]
        pools = {name: (name,) for name in texts}
        pools.update(training_union=TRAIN, earlier_dev_and_calibration_union=OTHER, all_sources=TRAIN + OTHER)
        stats = {}
        for alias, names in pools.items():
            corpus = [d for name in names for d in texts[name]]
            gold_names = set().union(*(annotated.get(n, set()) for n in names))
            stats[alias] = summarize(rows, corpus, gold_names)
        report["checks"][split] = dict(sha256=assessment.PINS[split], documents=len(rows),
                                     mentions=len(mentions), distinct_literals=len(set(mentions)), pools=stats)
    result = (json.dumps(report, ensure_ascii=True, indent=2, sort_keys=True) + "\n").encode()
    if RESULT.exists():
        require(RESULT.read_bytes() == result)
    else:
        RESULT.parent.mkdir(parents=True, exist_ok=True)
        with RESULT.open("xb") as f:
            f.write(result)
    print(json.dumps(dict(documents=report["source_documents"], sha256=sha(result),
                          aggregate={k: v["pools"]["all_sources"] for k, v in report["checks"].items()})))
    return 2 if any(v["pools"]["all_sources"]["nfkc_exact_documents"] for v in report["checks"].values()) else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        print("BLOCKED: source or receipt verification failed", file=sys.stderr)
        sys.exit(2)
