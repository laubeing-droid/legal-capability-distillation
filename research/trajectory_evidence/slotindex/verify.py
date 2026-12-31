"""Check the published mathematical receipts offline. No network or Lean execution."""
from hashlib import sha256
import csv
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RUN = HERE / "52983838722"
HEAD = "f5b68026e189d8f1cb0f800011f1a04537f20fe9"
STAGES = (1064, 1120, 1211, 1312, 1383, 1477, 1677, 1776, 1899, 2000, 2007, 2095, 2187, 2293, 2334, 2392)
MODULES = ('SlotTable', 'SlotOrder', 'PairBill', 'FirstBill', 'SlotMeter', 'LiveOnce', 'LivePrice', 'IndexedGate', 'RouteCharge', 'CallPlan', 'SlotJoint')


def digest(data):
    return sha256(data).hexdigest()


def check_hashes(manifest, base):
    rows = manifest.read_text().splitlines()
    for line in rows:
        key, name = line.split("  ", 1)
        path = (base / name).resolve()
        assert path.is_relative_to(base) and digest(path.read_bytes()) == key, name
    assert len({line.split("  ", 1)[1] for line in rows}) == len(rows)
    return len(rows)


def check_tariffs():
    """Reprice the fixed fixture from its records and the reported stop positions."""
    with (HERE / "batch.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 20 == len({t["case"] for t in rows})
    assert all(t["old_pass"] == t["new_pass"] for t in rows)
    assert [t["old_pass"] for t in rows] == ["true"] * 10 + ["false"] * 10
    for t in rows:
        calls = [] if t["cuts"] == "-" else t["cuts"].split("|")
        if calls:
            assert calls[0] == "T8" and calls[1:] == ["L" + str(j) for j in range(len(calls)-1)]
        for side in ("old", "new"):
            auth = 0
            for cut in calls:
                full = cut[0] == "L"
                # Epoch mismatch exits before ticket verification in this fixture.
                tickets = full and t["case"] != "epoch_change"
                if side == "new" and t["share"] == "true":
                    work = (4+1, 1, 1, 1)
                else:
                    work = (4+4+2+full+tickets, 1+full+tickets, 2, 1+tickets)
                auth += sum(x*y for x, y in zip(work, (1, 3, 2, 2), strict=True))
            assert auth == int(t[side+"_checks"]), t
            if t["old_pass"] != "true":
                continue
            seq = list(range(8)) + [6, 5, 3, 7]
            m, n = len(seq), int(t["limit"])
            old = m*m + sum(i == j for i in seq for j in seq) + 8
            seen = []
            for i in seq:
                if i in seen:
                    old += seen.index(i) + 1
                else:
                    old += len(seen)
                    seen.insert(0, i)
            old += len(seen)*len(seen).bit_length() + n
            direct = 1 + m + n*(1+int(t["slot_rate"])) + 3*m + 3*n
            new = 1 + m + (direct if t["route"] == "indexed" else old)
            assert old == int(t["old_join"]) and new == int(t["new_join"])
            total = (12+120+4+5) + (94+8+13+2+2+25+3+6) + auth
            total += old if side == "old" else new + int(t["residual"])
            assert total == int(t[side+"_quote"]), t
    print("20 paired verdicts and authorization subtotals, 10 accepted tariff pairs checked")



def check(job):
    check_tariffs()
    assert job["head_sha"] == HEAD and job["id"] == 164049312036
    assert job["status"] == "completed" and job["conclusion"] == "success"
    assert str(job["run_id"]) == RUN.name
    assert len(job["steps"]) == 19 and all(s["conclusion"] == "success" for s in job["steps"])
    assert check_hashes(HERE / "code.sha256", ROOT) == 14
    assert (HERE / "local-fresh.log").read_text().strip() == "replaying ReviewSlotIndex with --fresh"
    assert digest((HERE / "compare.txt").read_bytes()) == "24af36b651768a541873704d12e142801034c49e578b90d10dc827df758aeef0"
    assert digest((HERE / "math.sha256").read_bytes()) == "5c921119e8cdb12a2e0cf5ab0adeb14ba8f8e621723919398249d829d1e8e7db"
    assert len((HERE / "input.sha256").read_text().splitlines()) == 6
    manifest = HERE / "SHA256SUMS"
    check_hashes(manifest, HERE)
    paths = {str(Path(line.split("  ", 1)[1])) for line in manifest.read_text().splitlines()}
    assert paths == {str(p.relative_to(HERE)) for p in HERE.rglob("*") if p.is_file() and p != manifest}
    assert digest((HERE / "input.sha256").read_bytes()) == "f7a0289e78d5ed0d2e41294e764c6e1cfd9ff97d82b40dfb68fb821bd210e2ec"
    checks, cases = [], 0
    for note in sorted(HERE.glob("review-*.md")):
        blocks = re.findall(rb"^```lean\n(.*?)^```", note.read_bytes(), re.S | re.M)
        assert len(blocks) == 1
        for i, block in enumerate(blocks, 1):
            cases += len(re.findall(rb"^example", block, re.M))
            checks.append(f"{note.name} {i} {digest(block)} 0 0")
    assert cases == 6 and len(checks) == 2 and checks == (HERE / "review-check.txt").read_text().splitlines()
    a = ROOT / "research/trajectory_controlled"
    y = (a / "local-axioms.txt").read_bytes()
    z = (a / "rectified/local-axioms.txt").read_bytes()
    assert z.startswith(y)
    split = y.index(b"'TraceA.audited'")
    pieces = (y[:split], y[split:], z[len(y):],
              (HERE.parent / "g20/additional-axioms.txt").read_bytes(),
              (HERE.parent / "r34/additional-axioms.txt").read_bytes(),
              (HERE.parent / "r78/additional-axioms.txt").read_bytes(),
              (HERE.parent / "r917/additional-axioms.txt").read_bytes(),
              (HERE.parent / "r18/additional-axioms.txt").read_bytes(),
              (HERE.parent / "r1921/additional-axioms.txt").read_bytes(),
              (HERE.parent / "continuation/additional-axioms.txt").read_bytes(),
              (HERE.parent / "continuation/field-axioms.txt").read_bytes(),
              (HERE.parent / "scope/additional-axioms.txt").read_bytes(),
              (HERE.parent / "chronicle/additional-axioms.txt").read_bytes(),
              (HERE.parent / "sharedrun/additional-axioms.txt").read_bytes(),
              (HERE.parent / "frontier/additional-axioms.txt").read_bytes(),
              (HERE / "additional-axioms.txt").read_bytes())
    full = b"".join(pieces)
    assert digest(b"".join(pieces[:-8])) == "8a20b6e8bd35af7ff820f70e7ce258b84cb2fdc1d1da0588641aae91a5a1c474"
    assert digest(b"".join(pieces[:-7])) == "23758706c9eb978436a4865508f338a5d55cf27cb0ccaa62913e9949aa4db7a9"
    assert digest(b"".join(pieces[:-6])) == "9d42065d1c7ed03a0b8df70076661ef10c51a64a85d5c2f55ebf39fbe3586314"
    assert digest(b"".join(pieces[:-5])) == "4517c6a8dabcb7c8dea94f139674d33a9ca093a0e0f766fad570d60e19d84098"
    previous = b"".join(pieces[:-4])
    assert len(previous) == 155675 and digest(previous) == "474d7374a5b06d09dc936c4d3a9743abfa5ed468d31ac073e2ffedae615ca7fb"
    prev = b"".join(pieces[:-3])
    assert len(prev) == 162266 and digest(prev) == "29c3e9ba6100064ab8b462dbdf0809899f7bc97437b41f6a29082d7b8995d795"
    prior = b"".join(pieces[:-2])
    assert len(prior) == 170319 and digest(prior) == "41dfba0718ae0a37788604bd654f870e58a075eb09d4ddfc0e4eeb7714102d53"
    last = b"".join(pieces[:-1])
    assert len(last) == 173407 and digest(last) == "69f9faa9d897a43a4b465f604f7cac93376755a665959d91701b7501edbb3662"
    assert len(full) == 177656 and digest(full) == "b7074a8bcd6eea7424c448d01060e07dcbf32c064d88c1f45ffd3e0b8e71237e"
    assert (HERE / "local-gate.log").read_text().splitlines() == [
        "A_SLOT_INDEX_AUDIT 2392 58 " + digest(full), "ReviewSlotIndex.out: OK",
        "replaying ReviewSlotIndex with --fresh", "A_SLOT_INDEX_FRESH_OK"]
    expected = []
    for module in MODULES:
        stage = "slotindex"
        src = ROOT / f"research/trajectory_verification/{stage}/{module}.lean"
        for name in re.findall(r"^theorem (\S+)", src.read_text(), re.M):
            expected.append(f"{module}.{name}")

    raw = [(RUN / f"{k}.log").read_bytes() for k in ("lean", "g20", "r34", "r78", "r917", "r18", "r1921", "cont", "fields", "scope", "chronicle", "sharedrun", "frontier", "slotindex")]
    segments = [re.sub(rb"^\d{4}-\d\d-\d\dT\S+Z ", b"", r, flags=re.M) for r in raw]
    out = b"\n".join(segments)
    for m in (b"A_FROZEN_OUTPUTS_OK 1064 1120 1211", b"A_KERNEL_REPLAY_OK",
              b"A_RECTIFIED_KERNEL_REPLAY_OK", b"A_G_AUDIT 1312 101 ",
              b"A_G_FRESH_OK", b"A_R34_AUDIT 1383 71 ", b"Review34.out: OK",
              b"replaying Review34 with --fresh", b"A_R34_FRESH_OK",
              b"A_R78_AUDIT 1477 94 ", b"Review78.out: OK",
              b"replaying Review78 with --fresh", b"A_R78_FRESH_OK",
              b"A_R917_AUDIT 1677 200 ", b"Review917.out: OK",
              b"replaying Review917 with --fresh", b"A_R917_FRESH_OK",
              b"A_R18_AUDIT 1776 99 ", b"ReviewR18.out: OK",
              b"replaying ReviewR18 with --fresh", b"A_R18_FRESH_OK",
              b"A_R1921_AUDIT 1899 123 ", b"Review1921.out: OK",
              b"replaying Review1921 with --fresh", b"A_R1921_FRESH_OK",
              b"A_CONT_AUDIT 2000 101 ", b"ReviewContinuation.out: OK",
              b"replaying ReviewContinuation with --fresh", b"A_CONT_FRESH_OK",
              b"A_FIELDS_AUDIT 2007 7 ", b"ReviewFields.out: OK",
              b"replaying ReviewFields with --fresh", b"A_FIELDS_FRESH_OK",
              b"A_SCOPE_AUDIT 2095 88 ", b"ReviewScope.out: OK",
              b"replaying ReviewScope with --fresh", b"A_SCOPE_FRESH_OK",
              b"A_CHRONICLE_AUDIT 2187 92 ", b"ReviewChronicle.out: OK",
              b"replaying ReviewChronicle with --fresh", b"A_CHRONICLE_FRESH_OK",
              b"A_SHARED_RUN_AUDIT 2293 106 ", b"ReviewSharedRun.out: OK",
              b"replaying ReviewSharedRun with --fresh", b"A_SHARED_RUN_FRESH_OK",
              b"A_FRONTIER_AUDIT 2334 41 ", b"ReviewFrontier.out: OK",
              b"replaying ReviewFrontier with --fresh", b"A_FRONTIER_FRESH_OK",
              b"A_SLOT_INDEX_AUDIT 2392 58 ", b"ReviewSlotIndex.out: OK",
              b"replaying ReviewSlotIndex with --fresh", b"A_SLOT_INDEX_FRESH_OK"):
        assert m in out, m
    assert not re.search(rb"(sorryAx|: warning|: error|##\[error\])", out)
    names, prefix = [], b""
    for piece, n, i in zip(pieces, STAGES, (0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13), strict=True):
        prefix += piece
        assert piece in segments[i]
        if n == 1120:  # digest occurs on a runner path line outside the excerpt
            assert digest(prefix) == "6d5fdd2299bc20c2b615e61edb16843e751e1ad9c741ee083bafcd85b35368e3"
            assert b"A_LOCAL_AUDIT 1120 56" in out
        else:
            assert digest(prefix).encode() in out
        for line in re.sub(r",\n\s+", ", ", piece.decode()).splitlines():
            m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
            assert m, line
            names.append(m[1])
            if m[2]:
                assert set(m[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
        assert len(names) == len(set(names)) == n
        print(n, len(prefix), digest(prefix))
    assert (RUN / "runner.log").read_bytes().count(b"##[warning]") == 1
    assert b"A_SLOT_INDEX_AUDIT 2392 58 " + digest(full).encode() in segments[-1]
    assert names[2334:] == expected and len(expected) == 58
    assert "Closure20.draftWitnessRejected20" in names
    assert "Closure20.compiledMiniTransformerWhiteBoxClosureWitness20" not in names
    print("Verified staged declarations and retained kernel receipts")


def check_original(path):
    raw = path.read_bytes()
    info = json.loads((RUN / "segments.json").read_text())
    assert HEAD.encode() in raw and b"##[error]" not in raw and b"sorryAx" not in raw
    assert len(raw) == info["bytes"] and digest(raw) == info["sha256"]
    assert b"6d5fdd2299bc20c2b615e61edb16843e751e1ad9c741ee083bafcd85b35368e3" in raw
    lines = raw.splitlines(keepends=True)
    for name, ranges in info["lines"].items():
        assert name in {"lean", "g20", "r34", "r78", "r917", "r18", "r1921", "cont", "fields", "scope", "chronicle", "sharedrun", "frontier", "slotindex", "runner"}
        assert all(1 <= a <= b <= len(lines) for a, b in ranges)
        selected = b"".join(b"".join(lines[a-1:b]) for a, b in ranges)
        assert selected == (RUN / (name + ".log")).read_bytes()
    assert set(info["lines"]) == {"lean", "g20", "r34", "r78", "r917", "r18", "r1921", "cont", "fields", "scope", "chronicle", "sharedrun", "frontier", "slotindex", "runner"}
    print("All retained excerpts match the raw job log byte for byte")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) > 4:
        raise SystemExit("Run python3 -IB verify.py [original-job.log [handoff-dir [math-dir]]]")
    check(json.loads((RUN / "job.json").read_text()))
    if len(sys.argv) >= 2:
        check_original(Path(sys.argv[1]))
    if len(sys.argv) >= 3:
        folder = Path(sys.argv[2]).resolve()
        assert check_hashes(HERE / "input.sha256", folder) == 6
        assert check_hashes(folder / "SHA256SUMS", folder) == 5
        print("Verified six frozen public inputs and the nested manifest")
    if len(sys.argv) == 4:
        assert check_hashes(HERE / "math.sha256", Path(sys.argv[3]).resolve()) == 8
        print("Verified eight public reference files by content")
