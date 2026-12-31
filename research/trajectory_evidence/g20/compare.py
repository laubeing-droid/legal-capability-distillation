"""Read-only comparison of the two public G handoffs with the A commits.

This checks text for these frozen sources only. It cannot establish logical
equivalence, source authenticity, or that the models execute correctly.
The actual proof check is performed by Lean and the kernel replay.
"""
from hashlib import sha256
from pathlib import Path
import csv
import gzip
import re
import subprocess

HERE = Path(__file__).resolve().parent
G = "78872fe89ed2aeed3a509780a340aee6ac8433c0"
DELTA = "3353a94184dbe893b4108e6d76fbc4969636e359"
A = "9ce9497df6dca228e9e5d129eee8c95bb13ac84c"
FINAL = "e21cfbd5a0a335f4993c0ac04a49f4f0ece645ee"
SRC = "research/transfer_unified/"
DST = "research/trajectory_verification/g20/"
CLAIM = "compiledMiniTransformerWhiteBoxClosureWitness20"
BAD_HASH = "7966e704f4cf3949e5c65b99c351e3ce55168a91971f39f82eef0e94f0e9e1ea"


def git_files(rev, prefix, count):
    result = {}
    for row in (HERE / "inputs" / (rev[:7] + ".sha256")).read_text().splitlines():
        digest, name = row.split("  ", 1)
        buf = subprocess.check_output(["git", "show", rev + ":" + prefix + name], cwd=HERE)
        assert sha256(buf).hexdigest() == digest, (rev, name)
        result[name] = buf.decode()
    assert len(result) == count
    return result


def norm(s):
    return " ".join(s.split())


def public(s):
    items = {}
    # These sources have two equation proofs and one direct pair proof.
    # A line-ending ":=" also occurs inside several let-bound statements.
    for m in re.finditer(r"^theorem (\w+)\s+(.*?)(?=^\S|\Z)", s, re.M | re.S):
        name, body = m.groups()
        marker = " := by"
        if name in {"evalLinearRows20_length", "applyRoPEVec20_length"}:
            marker = "\n  |"
        if name == "rejectedOperands20":
            marker = " :=\n  ⟨rfl,rfl⟩"
        assert marker in body, name
        items[name] = norm(body.split(marker, 1)[0])
    assert list(items) == re.findall(r"^theorem (\w+)", s, re.M)
    return items


def fields(s):
    s = s.split("structure WhiteBoxEndToEndCertificate20", 1)[1]
    s = s.split("theorem openTransformerWhiteBoxToControlledEndToEnd20", 1)[0]
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    frags = re.split(r"^  (\w+) :\n", s, flags=re.M)
    return {key: norm(ty) for key, ty in zip(frags[1::2], frags[2::2])}


def verify(g, a, rev):
    ok, added = set(), set()
    for filename in sorted(k for k in g if k.endswith(".lean")):
        before, after = public(g[filename]), public(a[DST + filename])
        rejected = {CLAIM} if filename == "Closure20.lean" else set()
        assert before.keys() - after.keys() == rejected
        for k in before.keys() - rejected:
            assert before[k] == after[k], (filename, k)
            ok.add(filename[:-5] + "." + k)
        added.update(filename[:-5] + "." + k for k in after.keys() - before.keys())
    closure = a[DST + "Closure20.lean"]
    draft = norm(closure.split("def draftWitness20 : Prop :=", 1)[1]
                 .split("theorem draftWitnessRejected20", 1)[0])
    assert public(g["Closure20.lean"])[CLAIM] == ": " + draft
    assert sha256(draft.encode()).hexdigest() == BAD_HASH
    expected = fields(g["Closure20.lean"])
    actual = fields(closure)
    assert len(expected) == (11 if rev == A else 12)
    assert all(actual[k] == ty for k, ty in expected.items())
    assert len(actual) == (11 if rev == A else 13)
    entries = re.findall(r"^'([^']+)'", (HERE / "additional-axioms.txt").read_text(), re.M)
    assert (len(ok), len(added), len(entries)) == (91, 10, 101)
    assert ok | added == set(entries)
    assert "Closure20.draftWitnessRejected20" in added
    print(rev, "91 headers, 1 refuted draft, 10 diagnostics incl. refutation, fields", len(actual))
    return actual


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O")
    g = git_files(G, SRC, 13)
    delta = git_files(DELTA, SRC + "final-handoff/", 8)
    first = verify(g, git_files(A, "", 9), A)
    final = verify({**g, **delta}, git_files(FINAL, "", 9), FINAL)
    assert final["provisionalCostVectorComparison"] == first["trichotomyCounterexampleBoundaries"]
    root = HERE / "rejections"
    with (root / "index.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == 8
    for row in rows:
        name = row["version"] + "-" + row["module"] + ".log.gz"
        raw = gzip.decompress((root / name).read_bytes())
        assert len(raw) == int(row["bytes"]) and sha256(raw).hexdigest() == row["sha256"]
        for kind in ("error", "warning"):
            pattern = r"^" + row["module"] + r"\.lean:\d+:\d+: " + kind + r"\b"
            assert len(re.findall(pattern, raw.decode(), re.M)) == int(row[kind + "s"])
    print("Original compiler diagnostics checked", len(rows))


if __name__ == "__main__":
    main()
