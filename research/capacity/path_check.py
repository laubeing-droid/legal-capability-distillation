"""Independent finite audit of fixed legal paths, Python 3 stdlib only.

Run from the repository root:
  python3 -B research/capacity/path_check.py | cmp - research/capacity/path_result.json

Only the three listed lex-8 dev members are opened. No text, inference, training
or labels. Positions inside CLS and SEP are the archived direct lexical frame.
The hashed Viterbi source defines initial state O, free end and BIO legality.
"""
import ast
from fractions import Fraction
import hashlib
import io
import json
import math
from pathlib import Path
import struct
import zipfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "ner4/results/receipts.zip"
PINS = {
    "cost.json": "8df7b6518c6e57c44340d10279aeecfce0cc0a30812f00d03c4866fadceaea39",
    "raw.npz": "f2acc68104ebead251736339f5b0756e9c04bf1a5efa2f331ec29bf622fa54c1",
    "trace.jsonl": "716582d4b6806c718b6a7a8a82c019222203b94d4cf9e1a4925b3f483a9387e0",
}
DECODER = "88951c02d798434cb0c6f4c450215fb1aa3188c8d5609e8c8c0a2bcc5c188872"
LABELS = range(7)


def check(ok, name):
    if not ok:
        raise ValueError(name)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def array(z, name, dtype, shape, fmt):
    """Read only these exact, little-endian, numeric NPY v1 arrays."""
    buf = z.read(name + ".npy")
    check(buf[:8] == b"\x93NUMPY\x01\x00", name)
    end = 10 + int.from_bytes(buf[8:10], "little")
    header = ast.literal_eval(buf[10:end].decode("ascii").strip())
    check(header == dict(descr=dtype, shape=shape, fortran_order=False), name)
    data = list(struct.iter_unpack(fmt, buf[end:]))
    check(len(data) == shape[0], name)
    return data


def best_two(z):
    """DP 1. Top two distinct prefixes by end state. Reverse tuple breaks ties
    exactly as smallest predecessor, then smallest final label, in the TS code.
    An omitted prefix has two better ones with the very same future options.
    """
    state = {0: [(0, ())]}
    for row in z:
        nxt = {}
        for k, paths in state.items():
            for j, x in enumerate(row):
                if j in (2, 4, 6) and k not in (j-1, j):
                    continue
                nxt.setdefault(j, []).extend((s+x, (j,)+p) for s, p in paths)
        state = {k: sorted(v, key=lambda t: (-t[0], t[1]))[:2] for k,v in nxt.items()}
    ranked = sorted(((-s, p) for paths in state.values() for s,p in paths))
    return [(-s, p[::-1]) for s,p in ranked[:2]]


# DP 2. An independent transition description from each previous category.
OPEN = (0, 1, 3, 5)
NEXT = (OPEN, OPEN+(2,), OPEN+(2,), OPEN+(4,), OPEN+(4,), OPEN+(6,), OPEN+(6,))


def best_excluding(z, winner):
    """Max over positions where a rival differs. Prefix includes the current
    emission, suffix excludes it. Every different path appears at least once.
    """
    left = []
    before = {0: 0}
    for row in z:
        scores = {}
        for k in before:
            for j in NEXT[k]:
                val = before[k]+row[j]
                if j not in scores or val > scores[j]:
                    scores[j] = val
        left.append(scores)
        before = scores
    right = [0]*7
    excluded = []
    for i in range(len(z)-1, -1, -1):
        excluded.append(max(v+right[k] for k,v in left[i].items() if k != winner[i]))
        right = [max(z[i][j]+right[j] for j in NEXT[k]) for k in LABELS]
    return right[0], max(excluded)


def radius(z, score, winner):
    """Exact worst-case L∞ bound on independent additive logit errors.
    For h differing positions, a competitor gains at most 2*h*delta.
    Simultaneously lowering winning entries by delta and raising the others
    by delta attains that gain against every competitor. Boundary ties count
    as failure of guaranteed uniqueness, even if deterministic ties favor p*.
    """
    frontier = {(0,0): 0}
    for row, win in zip(z, winner, strict=True):
        nxt = {}
        for (k,h), v in frontier.items():
            for j in NEXT[k]:
                key = (j, h+(j != win))
                if key not in nxt or v+row[j] > nxt[key]:
                    nxt[key] = v + row[j]
        frontier = nxt
    return min((Fraction(score-v, 2*h), h) for (j,h),v in frontier.items() if h)


def audit(z):
    (score, winner), (other, runner) = best_two(z)
    check(winner != runner and score >= other, "distinct paths")
    check((score, other) == best_excluding(z, winner), "independent max-marginal check")
    rho,h = radius(z, score, winner)
    check(0 <= Fraction(score-other, 2*len(z)) <= rho, "radius")
    # At the exact boundary the old optimum still wins weakly and a rival ties.
    # All calculations use integers in a common denominator, including ties.
    n,d = rho.numerator, rho.denominator
    tied = [[v*d + (-n if j==win else n) for j,v in enumerate(row)]
            for win,row in zip(winner,z,strict=True)]
    a,b = best_two(tied)
    check(a[0] == b[0] == score*d - n*len(z), "tie witness")
    return score, other, winner, rho, h, sum(a != b for a,b in zip(winner,runner,strict=True))


def synthetic():
    """Supplied one-token counterexample, exact decimal semantics."""
    row = [1000,1001,12000,-10000,-10000,-10000,-10000]
    score, other, winner, rho, h, _ = audit([row])
    check((score, other, winner, rho) == (1001,1000,(1,),Fraction(1,2)), "one-word case")
    weights = [math.exp((x-max(row))/1000) for x in row]
    p = sorted((w/sum(weights) for w in weights),reverse=True)
    return dict(tau=1, greedy="I-PER", legal="B-PER", second="O", gap="1/1000",
                radius="1/2000", row_margin=p[0]-p[1],
                normalized_row_entropy=-sum(v*math.log(v) for v in p)/math.log(7))


def main():
    check(sha((ROOT/"ner/viterbi.ts").read_bytes()) == DECODER, "decoder")
    with zipfile.ZipFile(SOURCE) as z:
        data = {k: z.read("devrun/lex-8/"+k) for k in PINS}
    check({k:sha(v) for k,v in data.items()} == PINS, "receipts")
    meta = json.loads(data["cost.json"])
    tau = Fraction(meta["tau"])
    check(tau > 0 and meta["name"] == "lex-8" and meta["stage"] == "dev", "context")
    check(meta["raw"] == PINS["raw.npz"] and meta["trace"] == PINS["trace.jsonl"], "binding")
    with zipfile.ZipFile(io.BytesIO(data["raw.npz"])) as z:
        raw = array(z,"direct","<f4",(958,7),"<7f")
        sizes = [x for x, in array(z,"direct_sizes","<i8",(24,),"<q")]
    check(sum(sizes) == len(raw) and min(sizes) >= 3, "segments")
    check(all(math.isfinite(v) for row in raw for v in row), "finite logits")
    # Exact dyadics for all archived FP32 emissions. A single positive global
    # temperature divides all path scores and gaps by the same number.
    scale = max(v.as_integer_ratio()[1] for row in raw for v in row)
    offset = 0
    results = []
    for size,line in zip(sizes,data["trace.jsonl"].splitlines(),strict=True):
        rec = json.loads(line)
        active = raw[offset+1:offset+size-1]
        offset += size
        ints = [[int(v*scale) for v in row] for row in active]
        score, other, winner, rho, h, h2 = audit(ints)
        direct = rec["direct"]
        check((0,)+winner+(0,) == tuple(direct["selected"]), "archived legal path")
        diffs = [i for i,(row,j) in enumerate(zip(ints,winner,strict=True),1)
                 if row.index(max(row)) != j]
        check(diffs == direct["diff"], "archived disagreements")
        gap = Fraction(score-other,scale)
        results.append(dict(id=rec["id"], tokens=len(winner), changed=len(diffs),
                            best_raw=str(Fraction(score,scale)), second_raw=str(Fraction(other,scale)),
                            gap_raw=str(gap), gap_scaled=float(gap/tau), second_hamming=h2,
                            sufficient_raw=float(gap/(2*len(winner))),
                            critical_raw=str(rho/scale), critical_hamming=h))
    def values(k):
        return [Fraction(r[k]) for r in results]
    low = min(values("critical_raw"))
    gap = min(values("gap_raw"))
    total = sum(r["changed"] for r in results)
    docs = sum(r["changed"]>0 for r in results)
    check((len(results),sum(r["tokens"] for r in results),total,docs) == (24,910,16,9), "dev totals")
    return dict(source="ner4/results/receipts.zip!devrun/lex-8",sha256=PINS,decoder=DECODER,
                tau=float(tau),tau_exact=str(tau),synthetic=synthetic(),
                summary=dict(segments=len(results),tokens=910,changed=total,affected_segments=docs,
                     ties=values("gap_raw").count(0),min_gap_raw=float(gap),
                     min_gap_scaled=float(gap/tau),min_sufficient_raw=min(r["sufficient_raw"] for r in results),
                     min_critical_raw=float(low),min_critical_scaled=float(low/tau),
                     runner_up_only_overstates_radius=sum(Fraction(r["critical_raw"]) <
                         Fraction(r["gap_raw"])/(2*r["second_hamming"]) for r in results),
                     critical_segments=[r["id"] for r in results if Fraction(r["critical_raw"])==low],
                     strict_improvements=sum(Fraction(r["critical_raw"]) >
                         Fraction(r["gap_raw"])/(2*r["tokens"]) for r in results)),
                records=results)


if __name__ == "__main__":
    print(json.dumps(main(),sort_keys=True,indent=2,allow_nan=False))
