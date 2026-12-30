"""Recompute from local archives. A repository-only pass does not certify the two teachers."""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from signals import check

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def data(name):
    return json.loads((HERE/name).read_bytes())


def match(program, expected, *args):
    raw = subprocess.check_output([sys.executable, "-B", str(HERE/program), *map(str, args)])
    check(raw == (HERE/expected).read_bytes(), expected)
    print("MATCH", expected, sha256(raw).hexdigest())


def validate_frozen():
    for f, dig in data("sources.json")["frozen"]["files"].items():
        check(sha256((ROOT/f).read_bytes()).hexdigest() == dig, f)
    for row in (ROOT/"research/capacity/SHA256SUMS").read_text().splitlines():
        dig, f = row.split(None, 1)
        check(sha256((ROOT/f).read_bytes()).hexdigest() == dig, f)
    print("MATCH prior research manifest and frozen local references")


def product():
    with localcontext() as ctx:
        ctx.prec = 64
        for den, n in [(10_000, 29_956), (1_000_000, 2_995_731)]:
            base = Decimal(1) - Decimal(1)/den
            check(base**n <= Decimal(".05") < base**(n-1), "zero-event bound")
    ex = json.loads((ROOT/"ner4/results/host-check.json").read_bytes())["synthetic"]
    dev = json.loads((ROOT/"ner4/results/dev/disagreement.json").read_bytes())["lex-8"]
    check(ex["row"] == "I-PER" and ex["path"] == "B-PER" and
          abs(ex["gapLegal"]-0.001) < 1e-12 and ex["margin"] > 0.9999 and
          abs(ex["entropy"] - 0.000206) < 1e-6, "prior regression")
    check(dev == {"changes": 16, "docs": 9, "to_O": 2, "tokens": 910}, "prior dev")
    print("MATCH risk arithmetic and prior decoder receipts only")


def summary():
    blocks = data("qwen.json")["blocks"]
    check([r["minor"] for r in blocks] == [24, 24, 47], "rank bounds")
    check(all(int(r["integer_det"]) and F(r["exclusive_uniform_error"]) > F(1, 2_000_000)
              for r in blocks), "shared tolerance")
    h = data("head.json")
    check(0 < F(h["min_squared_l2_centered"]) < 768, "zero-start")
    check(F(h["unit_first_contrast_linf_7coords"])**2 > 4 * 768, "diameter")
    print("PASS arithmetic constraints on stored certificates")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--b4", type=Path)
    parser.add_argument("--lca", type=Path)
    parser.add_argument("--math", type=Path)
    opts = parser.parse_args()
    if opts.math and not opts.lca:
        parser.error("--math requires --lca")
    validate_frozen()
    match("construction.py", "example.json")
    match("trace_evidence.py", "trace_result.json")
    product()
    summary()
    if opts.b4:
        match("signals.py", "qwen.json", "qwen", opts.b4)
    else:
        print("SKIP B4 source table")
    if opts.lca:
        match("signals.py", "head.json", "head", opts.lca)
    else:
        print("SKIP LCA original weights")
    if opts.math:
        match("sources.py", "sources.json", opts.lca, opts.math)
    else:
        print("SKIP local upstream Git objects")
    print("Lean is separate. No compiled proof is asserted.")


if __name__ == "__main__":
    main()
