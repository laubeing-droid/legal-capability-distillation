"""Exact offline certificates. Read local archival inputs only. No model execution."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[2]


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def pinned(path, digest):
    p = Path(path)
    with p.open("rb") as f:
        h = sha256()
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    check(h.hexdigest() == digest, p.name)
    return p


def inv(a):
    n = len(a)
    check(n > 0 and all(len(r) == n for r in a), "square")
    t = [[F(x) for x in row] + [F(i == j) for j in range(n)] for i, row in enumerate(a)]
    det = F(1)
    for i in range(n):
        k = next((k for k in range(i, n) if t[k][i]), None)
        check(k is not None, "singular minor")
        if i != k:
            t[i], t[k] = t[k], t[i]
            det = -det
        pivot = t[i][i]
        det *= pivot
        t[i] = [v / pivot for v in t[i]]
        for k, row in enumerate(t):
            if i != k and row[i]:
                t[k] = [x - row[i] * y for x, y in zip(row, t[i], strict=True)]
    x = [r[n:] for r in t]
    for i, row in enumerate(a):
        for j, col in enumerate(zip(*x)):
            check(sum(v * w for v, w in zip(row, col, strict=True)) == int(i == j),
                  "exact inverse")
    return det, x


def query_block(k, col, n):
    # Ordered indices set by the archive. Reference row 0, no self-similarity.
    a = [[k[i][j] - k[0][j] for j in range(col, col+n)] for i in range(1, n+1)]
    det, x = inv(a)
    norm = max(sum(map(abs, row)) for row in x)
    radius = 1 / (2 * n * 10**6 * norm)
    check(det.denominator == 1, "integer determinant")
    return {"first_column": col, "minor": n, "integer_det": str(det),
            "exclusive_uniform_error": str(radius), "approx": float(radius)}


def qwen(b4):
    pins = {"compile.py": "d4f2a2bd36836da1a7afee207291f33c4f941d3c8b2390a65aa62f8c06ec959a",
            "kernel/base.json": "a5b6f25ca59eb5ebb12950b7500f6650438bb41e73883f25170654719677319c",
            "kernel/kernel.json": "ee803399ba169114961d52a6b10962cc0f1d24e323204a65be96bd8e728b1601"}
    for f, dig in pins.items():
        pinned(b4 / f, dig)
    src = json.loads((b4/"kernel/base.json").read_bytes())["inputs"]
    data = json.loads((b4/"kernel/kernel.json").read_bytes())
    k = data["base"]
    check(len(set(data["words"])) == len(k) == 96 and
          all(len(r) == 96 and all(type(x) is int for x in r) for r in k), "table")
    return {"pins": pins, "model": src["repo"], "revision": src["sha"],
            "original_sha_in_manifest": src["files"]["model.safetensors"]["sha256"],
            "blocks": [query_block(k, col, n) for col, n in [(48, 24), (72, 24), (48, 47)]]}


def head(lca):
    import onnx
    probe = pinned(ROOT/"ner/results/probe.json",
                   "9ede897a897d5f8ff0ba02c62c9bc4aabd481ac6269e5f44da911750a05d571e")
    index = pinned(ROOT/"ner/results/tensor-index.json",
                   "fa7f3b1385484f16341727c7849b61da51b8a72e85d6c515c710441a6232eb58")
    meta = json.loads(probe.read_bytes())
    idx = json.loads(index.read_bytes())
    model_hash = meta["files"]["model_int8pc.onnx"]["sha256"]
    model = pinned(lca/"models/ner-cn-v3/model_int8pc.onnx", model_hash)
    graph = onnx.load(model, load_external_data=False).graph
    producers = {o: n for n in graph.node for o in n.output}
    tensors = {v.name: v for v in graph.initializer}
    digests = {}

    def tensor(name, dims):
        t = tensors[name]
        check(list(t.dims) == dims and t.data_type == onnx.TensorProto.FLOAT and
              not t.external_data and bool(t.raw_data), "embedded FP32")
        digests[name] = sha256(t.raw_data).hexdigest()
        check(digests[name] == idx[name]["sha256"], name)
        return [F(x[0]) for x in struct.iter_unpack("<f", t.raw_data)]

    def parent(name, op):
        node = producers[name]
        check(node.op_type == op and not node.domain, name)
        return node.input

    bias, mm = parent("logits", "Add")
    state, weight = parent(mm, "MatMul")
    scaled, beta = parent(state, "Add")
    z, gamma = parent(scaled, "Mul")
    centered, denom = parent(z, "Div")
    inp, mean = parent(centered, "Sub")
    check(parent(mean, "ReduceMean")[0] == inp, "mean")
    variance, eps = parent(parent(denom, "Sqrt")[0], "Add")
    square = parent(variance, "ReduceMean")[0]
    base, exponent = parent(square, "Pow")
    check(base == centered, "variance")
    for name in (mean, variance):
        attrs = {v.name: onnx.helper.get_attribute_value(v) for v in producers[name].attribute}
        check(attrs == {"axes": [-1]}, "final axis, keepdims default")

    def scalar(name):
        check(len(parent(name, "Constant")) == 0, "constant")
        (att,) = producers[name].attribute
        check(att.name == "value" and att.t.data_type == onnx.TensorProto.FLOAT, "scalar")
        return F(struct.unpack("<f", att.t.raw_data)[0])

    check(scalar(exponent) == 2 and scalar(eps) > 0, "normalization")
    w = tensor(weight, [768, 7])
    g = tensor(gamma, [768])
    offset = tensor(beta, [768])
    bias7 = tensor(bias, [7])
    # Constraints on changes of six contrasts after featurewise scale, before translation.
    c = [[g[i] * (w[i*7+j] - w[i*7]) for i in range(768)] for j in range(1, 7)]
    # Real-arithmetic affine identity, checked without exporting any coefficients.
    intercept = [bias7[j] - bias7[0] +
                 sum(offset[i]*(w[i*7+j]-w[i*7]) for i in range(768)) for j in range(1, 7)]
    by_output = [[g[i]*w[i*7+j] for i in range(768)] +
                 [bias7[j]+sum(offset[i]*w[i*7+j] for i in range(768))] for j in range(7)]
    folded = [row+[d0] for row, d0 in zip(c, intercept, strict=True)]
    for j, row in enumerate(folded, 1):
        check(row == [x-y for x, y in zip(by_output[j], by_output[0], strict=True)],
              "commuting affine maps")
    folded_hash = sha256("".join(str(v)+"\n" for r in folded for v in r).encode()).hexdigest()
    a = [[row[i] - row[6] for i in range(6)] for row in c]
    det, x = inv(a)
    # First unit target, with balancing coordinate 6. No latent vector exported.
    u = [row[0] for row in x]
    u.append(-sum(u))
    check(sum(u) == 0 and all(sum(v * t for v, t in zip(row[:7], u, strict=True))
                              == int(i == 0) for i, row in enumerate(c)), "protected factors")
    check(all(row[0] for row in a), "one direction couples all readouts")
    d = []
    for row in c:
        avg = sum(row)/768
        d.append([v - avg for v in row])

    def dot(v, w):
        return sum(i*j for i, j in zip(v, w, strict=True))

    _, gi = inv([[dot(r, s) for s in d] for r in d])
    star = [dot(gi[0], col) for col in zip(*d)]
    check(sum(star) == 0 and dot(star, star) == gi[0][0] and
          [dot(r, star) for r in c] == [1, 0, 0, 0, 0, 0], "min norm")
    check(gi[0][0] < 768 and dot(u, u) > 4 * 768, "ball comparison")
    return {"model": model_hash, "epsilon": str(scalar(eps)),
            "affine_identity_entries": sum(map(len, folded)),
            "affine_map_fraction_lines_sha256": folded_hash,
            "min_squared_l2_centered": str(gi[0][0]),
            "min_l2_centered_approx": float(gi[0][0]) ** .5, "tensors": digests, "det_on_zero_mean_basis": str(det),
            "rank": 6, "kernel_on_centered_space": 767 - len(a),
            "coupled_contrasts_on_first_direction": sum(row[0] != 0 for row in a),
            "unit_first_contrast_linf_7coords": str(max(map(abs, u))),
            "unit_first_contrast_l2_7coords_approx": float(sum(t*t for t in u)) ** .5}


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in {"qwen", "head"}:
        raise SystemExit("signals.py qwen B4_DIR | signals.py head LCA_DIR")
    result = {"head": head, "qwen": qwen}[sys.argv[1]](Path(sys.argv[2]))
    print(json.dumps(result, indent=2, sort_keys=True))
