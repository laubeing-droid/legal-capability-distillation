"""Offline recheck of archived arrays and receipts. Run with python -IB check.py.
Reads files only. Needs Pillow. No model, compilation, inference or reference scorer.
"""
import ast
import hashlib
import json
import math
import struct
from decimal import Decimal
from pathlib import Path

from PIL import Image

if not __debug__:
    raise SystemExit("Checks require assertions. Run without optimization.")

HERE = Path(__file__).resolve().parent
DATA = HERE / "set"
OUT = HERE / "results"
PAGES = [f"{i:02d}.png" for i in range(24)]
SIDES = ("original", "circuit")
RESULT_SUM = "8628c333a6206c91835458c759c8788d6ad5c2874210393447a920aac2449505"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def manifest(path, root, expected):
    items = [line.split() for line in path.read_text().splitlines()]
    assert len(items) == len(expected) and {name for _, name in items} == expected
    for sha, name in items:
        assert digest((root / name).read_bytes()) == sha, name


def frozen():
    assert digest((HERE / "FROZEN").read_bytes()) == (
        "0e6c7d3a3a57145bac4e39244db710d4460d0e3052dd1b096a4e8c8c13694622")
    manifest(HERE / "FROZEN", HERE, {"make.py", "extract.py", "bench.py",
             "run.py", "score.py", "pages.sha256", "protocol.md"})
    files = {"inputs/" + name for name in PAGES}
    files.update(f"truth/{i:02d}-{s}.png" for i in range(24) for s in ("ink", "print"))
    manifest(HERE / "pages.sha256", DATA, files)
    assert len({digest((DATA / "inputs" / p).read_bytes()) for p in PAGES}) == 24
    names = {f"{side}{i}{tail}" for i in range(3) for side in SIDES
             for tail in (".npy", ".json", "-judge.json")} | {"cost.jsonl", "build.json"}
    index = "".join(f"{digest((OUT / n).read_bytes())}  {n}\n" for n in sorted(names))
    assert digest(index.encode()) == RESULT_SUM
    print("frozen_files=7 pages=24 masks=48 result_files=20 results_sha256=" + RESULT_SUM)


def resource_check():
    log = [json.loads(line, parse_float=Decimal) for line in
           (OUT / "cost.jsonl").read_text().splitlines()]
    steps = ["extract"]
    for i in range(3):
        steps.extend(side + str(i) for side in (SIDES if i % 2 else reversed(SIDES)))
        steps.extend("score-" + side + str(i) for side in SIDES)
    assert [r["step"] for r in log] == steps
    assert all(r["code"] == 0 and r["core"] == 0 for r in log)
    cost = {r["step"]: r for r in log}

    def total(label, keys):
        cpu, ns, reads, writes = (sum(cost[k][f] for k in keys)
                                  for f in ("cpu_s", "wall_ns", "read_blocks", "write_blocks"))
        peak = max(cost[k]["peak_kib"] for k in keys)
        print(f"{label} {cpu:.6f} {ns} {peak} {reads} {writes}")
        return cpu, ns, peak

    print("step cpu_seconds wall_ns peak_kib read_blocks write_blocks")
    total("build", ["extract"])
    jobs = {s: [] for s in SIDES}
    for i in range(3):
        for side in SIDES:
            name = side + str(i)
            keys = [name, "score-" + name]
            jobs[side].extend(keys)
            total(name + "_incl_score", keys)
    original = total("original_total", jobs["original"])
    total("circuit_excl_build", jobs["circuit"])
    circuit = total("circuit_total", jobs["circuit"] + ["extract"])
    passed = circuit[0] < original[0] and circuit[1] < original[1] and circuit[2] <= original[2]
    print(f"resource_gate={passed}")
    return passed


def load(name):
    log = json.loads((OUT / (name + ".json")).read_text())
    assert log["lane"] == name[:-1] and log["provider"] == ["CPUExecutionProvider"]
    assert [p["page"] for p in log["pages"]] == PAGES
    raw = (OUT / (name + ".npy")).read_bytes()
    assert raw.startswith(b"\x93NUMPY\x01\x00")
    start = 10 + int.from_bytes(raw[8:10], "little")
    header = ast.literal_eval(raw[10:start].decode())
    assert header == {"fortran_order": False, "descr": "<f4", "shape": (24, 100, 6)}
    assert digest(raw[start:]) == log["ports"]
    vals = list(struct.iter_unpack("<6f", raw[start:]))
    assert len(vals) == 2400 and all(math.isfinite(x) for row in vals for x in row)
    return vals, [p["active"] for p in log["pages"]]


def switches(row):
    a, b, _, _, w, h = row
    return ((a > b) - (a < b), w > 0, h > 0, w*h <= .25,
            w > 0 and h > 0 and w*h <= .25 and a >= b)


def corners(row):
    _, _, x, y, w, h = row
    return [(2*x-w)*320, (2*y-h)*320, (2*x+w)*320, (2*y+h)*320]


def area(r):
    return (r[2]-r[0]) * (r[3]-r[1])


def overlap(a, b):
    both = math.prod(max(0, min(a[i+2], b[i+2])-max(a[i], b[i])) for i in (0, 1))
    return both, area(a) + area(b) - both


def decode(rows):
    order = sorted((i for i, row in enumerate(rows) if switches(row)[-1]),
                   key=lambda i: rows[i][1]-rows[i][0])
    keep, kills = [], []
    for i in order:
        for j in keep:
            common, union = overlap(corners(rows[i]), corners(rows[j]))
            if 2*common > union:
                kills.append([i, j])
                break
        else:
            keep.append(i)
    boxes = [[j, [math.floor(x+.5) for x in corners(rows[j])]] for j in keep]
    return order, kills, boxes


def mask(i, kind):
    with Image.open(DATA / "truth" / f"{i:02d}-{kind}.png") as img:
        assert img.size == (640, 640)
        return img.convert("L").point(lambda v: 255 if v >= 128 else 0)


def evaluate(name, values):
    judge = json.loads((OUT / (name + "-judge.json")).read_text())
    assert len(judge) == len(PAGES)
    for i, report in enumerate(judge):
        order, kills, keep = decode(values[i*100:(i+1)*100])
        assert (order, kills, keep) == (report["rank"], report["kills"], report["keep"])
        ink, paper = mask(i, "ink"), mask(i, "print")
        mark = ink.getbbox()
        assert bool(mark) == report["marked"]
        ok = not mark and not keep
        if mark and len(keep) == 1:
            _, box = keep[0]
            x, y, u, v = box
            if 0 <= x < u <= 640 and 0 <= y < v <= 640:
                common, union = overlap(mark, box)
                inside, whole = ink.crop(box).histogram()[255], ink.histogram()[255]
                protected = paper.crop(box).histogram()[255]
                assert [common, union] == report["iou"]
                assert report["ink"] == [inside, whole] and protected == report["printed"]
                ok = 2*common >= union and 20*inside >= 19*whole and protected == 0
        assert ok == report["passed"]
        if not ok and name == "original0":
            for q, b in keep:
                print(f"failed_page={i:02d} query={q} box={b} "
                      f"ink={ink.crop(b).histogram()[255]} print={paper.crop(b).histogram()[255]}")
    return judge


def compare():
    prior = None
    for i in range(3):
        left, right = "original" + str(i), "circuit" + str(i)
        a, empty = load(left)
        b, active = load(right)
        assert not any(empty)
        if prior is not None:
            assert prior == (a, b, active)
        prior = a, b, active
        assert [switches(x) for x in a] == [switches(y) for y in b]
        judge = evaluate(left, a)
        assert judge == evaluate(right, b)
        err = [max(abs(x[j]-y[j]) for x, y in zip(a, b)) for j in range(6)]
        logit = max(err[:2])
        pixel = max(err[2:])*640
        assert logit <= .001 and pixel <= .25
        drift = max(abs(l-r) for x, y in zip(a, b) for l, r in zip(corners(x), corners(y)))
        delta = sum(u != v for x, y in zip(a, b) for u, v in zip(x, y))
        missed = [j for j, p in enumerate(judge) if not p["passed"]]
        print(f"group={i} changed={delta}/14400 logit={logit} pixel={pixel} corner={drift} "
              f"protected_outputs=True passed_each={24-len(missed)}/24 failed={missed}")
    return active, not missed


def packed(active):
    # Reconcile recorded counters. The arrays do not contain hidden activations.
    build = json.loads((OUT / "build.json").read_text())
    dense = ideal = grouped = 0
    for key in ("912", "915", "920", "923"):
        (width, columns), nnz = build["heads"]["w" + key]
        assert nnz == width*columns
        for p in active:
            count, ideal_row, union, padded = p[key]
            assert 0 <= union <= width and union <= count <= 100*union
            assert ideal_row == count*columns and padded == 100*union*columns
            dense += 100*width*columns
            ideal += ideal_row
            grouped += padded
    size = sum(n for n, _ in build["files"].values())
    print(f"four_matrices_per_batch dense={dense} ideal={ideal} grouped={grouped}")
    print(f"reported_parameter_bytes={size} build_record_bytes={(OUT / 'build.json').stat().st_size}")


if __name__ == "__main__":
    frozen()
    cheaper = resource_check()
    activity, solved = compare()
    packed(activity)
    print(f"business_gate={solved} overall_acceptance={solved and cheaper}")
