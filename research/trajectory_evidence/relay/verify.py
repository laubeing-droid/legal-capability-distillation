"""Check the published mathematical receipts offline. No network or Lean execution."""
from hashlib import sha256
import csv
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RUN = HERE / "53002903875"
HEAD = "7cfa64aa84db93cf2cf756e516cba73c25e9c905"
STAGES = (1064, 1120, 1211, 1312, 1383, 1477, 1677, 1776, 1899, 2000, 2007, 2095, 2187, 2293, 2334, 2392, 2434)
MODULES = ('EchoFold', 'EchoBill', 'GroupReuse', 'GroupBill', 'RelayGate', 'Horizon', 'RelayPrice', 'RelayJoint', 'RelayTrial')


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
    """Reprice the recorded dispatches of this fixed four-row fixture."""
    with (HERE / "batch.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 24 == len({t["case"] for t in rows})
    assert all(t["old_pass"] == t["new_pass"] for t in rows)
    for t in rows:
        name = t["case"]
        n = lambda key: int(t[key])
        calls = [] if t["cuts"] == "-" else t["cuts"].split("|")
        if calls:
            assert calls[0] == "T8" and calls[1:] == ["L" + str(j) for j in range(len(calls)-1)]
        old = 4*3*len(calls)
        if name == "nonselected_late":
            assert calls == ["T8", "L0"]
            old = 4*3 + 2*3 + 2
        assert n("old_group") == old
        if t["probe"] == "hit":
            assert n("rows") == 4 and n("tags") == (108 if name.startswith("postdated") else 12)
            new = 1 + n("rows") + n("tags") + 4*3 + len(calls)-1
        elif t["probe"] == "miss":
            assert name == "nonselected_late" and (n("rows"), n("tags")) == (3, 7)
            new = old + 1 + n("rows") + n("tags")
        else:
            assert t["probe"] == "-" and (n("rows"), n("tags")) == (0, 0)
            new = old
        assert n("new_group") == new
        if t["old_pass"] == "true":
            assert n("route") == 2 and len(calls) == 7
            assert n("base") == (12+120+5+4) + 153+7 + (13+13+16+36+24) + 7*(4+2+2)
            echo = 8 + sum((3, 6, 7)) + 7 + 1 + sum(range(8))*n("copy")
            assert n("old_receipts") == echo
            fallback = name in ("group_only", "both_off", "low_volume_fallback")
            assert n("new_receipts") == (echo if fallback else 8+2*n("push")+1)
        for side in ("old", "new"):
            value = n("base") + n(side+"_extra") + n(side+"_group") + n(side+"_receipts")
            assert n(side+"_quote") == value + (n("route") if side == "new" else 0)
    print("24 paired verdicts, group subtotals, accepted receipt prices and totals checked")



def check_timeout(raw=None):
    first = HERE / "52993797779"
    job = json.loads((first / "job.json").read_bytes())
    assert (job["run_id"], job["id"]) == (52993797779, 164082739689)
    assert job["head_sha"] == "bab06bbfff1815cbee390eb4c72263eda82c3e7c"
    assert job["conclusion"] == "cancelled"
    assert [s["conclusion"] for s in job["steps"]] == ["success"]*17 + ["cancelled", "success", "success"]
    cause = json.loads((first / "timeout.json").read_bytes())
    assert len(cause) == 1 and cause[0]["message"] == "The job has exceeded the maximum execution time of 1h0m0s"
    rows = (first / "code.sha256").read_text().splitlines()
    current = (HERE / "code.sha256").read_text().splitlines()
    assert len(rows) == 12 and current[1:] == rows[1:]
    wf = ".github/workflows/trajectory-proof.yml"
    data = (ROOT / wf).read_bytes()
    assert data.count(b"    timeout-minutes: 75") == 1
    prior = data.replace(b"    timeout-minutes: 75", b"    timeout-minutes: 60")
    assert rows[0] == digest(prior) + "  " + wf
    assert current[0] == digest(data) + "  " + wf
    excerpt = (first / "stop.log").read_bytes()
    assert b"A_RELAY_AUDIT 2434 42 " in excerpt and b"ReviewRelay.out: OK" in excerpt
    assert b"##[error]The operation was canceled." in excerpt
    if raw is not None:
        buf = raw.read_bytes()
        assert len(buf) == 395752 and b"A_RELAY_FRESH_OK" not in buf
        assert digest(buf) == "8145b03522b6b4357a50ec33391fcf77be0beb81c83706820d738b0847814c26"
        assert excerpt == b"".join(buf.splitlines(keepends=True)[4464:4467])
    print("Prior timeout retained separately, eleven unchanged inputs and sole workflow time-limit change verified")


def check(job):
    check_tariffs()
    assert job["head_sha"] == HEAD and job["id"] == 164113299379
    assert job["status"] == "completed" and job["conclusion"] == "success"
    assert str(job["run_id"]) == RUN.name
    assert len(job["steps"]) == 20 and all(s["conclusion"] == "success" for s in job["steps"])
    assert check_hashes(HERE / "code.sha256", ROOT) == 12
    assert (HERE / "local-fresh.log").read_text().strip() == "replaying ReviewRelay with --fresh"
    assert digest((HERE / "compare.txt").read_bytes()) == "e3bf07ab4d742b7a62bd5d1f605c42d7b9396dc62626f2a3dfa2d1ac9173fcc5"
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
    assert cases == 4 and len(checks) == 2 and checks == (HERE / "review-check.txt").read_text().splitlines()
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
              (HERE.parent / "slotindex/additional-axioms.txt").read_bytes(),
              (HERE / "additional-axioms.txt").read_bytes())
    full = b"".join(pieces)
    assert digest(b"".join(pieces[:-9])) == "8a20b6e8bd35af7ff820f70e7ce258b84cb2fdc1d1da0588641aae91a5a1c474"
    assert digest(b"".join(pieces[:-8])) == "23758706c9eb978436a4865508f338a5d55cf27cb0ccaa62913e9949aa4db7a9"
    assert digest(b"".join(pieces[:-7])) == "9d42065d1c7ed03a0b8df70076661ef10c51a64a85d5c2f55ebf39fbe3586314"
    assert digest(b"".join(pieces[:-6])) == "4517c6a8dabcb7c8dea94f139674d33a9ca093a0e0f766fad570d60e19d84098"
    previous = b"".join(pieces[:-5])
    assert len(previous) == 155675 and digest(previous) == "474d7374a5b06d09dc936c4d3a9743abfa5ed468d31ac073e2ffedae615ca7fb"
    prev = b"".join(pieces[:-4])
    assert len(prev) == 162266 and digest(prev) == "29c3e9ba6100064ab8b462dbdf0809899f7bc97437b41f6a29082d7b8995d795"
    prior = b"".join(pieces[:-3])
    assert len(prior) == 170319 and digest(prior) == "41dfba0718ae0a37788604bd654f870e58a075eb09d4ddfc0e4eeb7714102d53"
    last = b"".join(pieces[:-2])
    assert len(last) == 173407 and digest(last) == "69f9faa9d897a43a4b465f604f7cac93376755a665959d91701b7501edbb3662"
    bound = b"".join(pieces[:-1])
    assert len(bound) == 177656 and digest(bound) == "b7074a8bcd6eea7424c448d01060e07dcbf32c064d88c1f45ffd3e0b8e71237e"
    assert len(full) == 180802 and digest(full) == "9ef346a015cde31a01969633876c1bdfb6dd250342f5a2bab9f605c7d7122a5f"
    assert (HERE / "local-gate.log").read_text().splitlines() == [
        "A_RELAY_AUDIT 2434 42 " + digest(full), "ReviewRelay.out: OK",
        "replaying ReviewRelay with --fresh", "A_RELAY_FRESH_OK"]
    expected = []
    for module in MODULES:
        stage = "relay"
        src = ROOT / f"research/trajectory_verification/{stage}/{module}.lean"
        for name in re.findall(r"^theorem (\S+)", src.read_text(), re.M):
            expected.append(f"{module}.{name}")

    raw = [(RUN / f"{k}.log").read_bytes() for k in ("lean", "g20", "r34", "r78", "r917", "r18", "r1921", "cont", "fields", "scope", "chronicle", "sharedrun", "frontier", "slotindex", "relay")]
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
              b"replaying ReviewSlotIndex with --fresh", b"A_SLOT_INDEX_FRESH_OK",
              b"A_RELAY_AUDIT 2434 42 ", b"ReviewRelay.out: OK",
              b"replaying ReviewRelay with --fresh", b"A_RELAY_FRESH_OK"):
        assert m in out, m
    assert not re.search(rb"(sorryAx|: warning|: error|##\[error\])", out)
    names, prefix = [], b""
    for piece, n, i in zip(pieces, STAGES, (0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14), strict=True):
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
    assert b"A_RELAY_AUDIT 2434 42 " + digest(full).encode() in segments[-1]
    assert names[2392:] == expected and len(expected) == 42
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
        assert name in {"lean", "g20", "r34", "r78", "r917", "r18", "r1921", "cont", "fields", "scope", "chronicle", "sharedrun", "frontier", "slotindex", "relay", "runner"}
        assert all(1 <= a <= b <= len(lines) for a, b in ranges)
        selected = b"".join(b"".join(lines[a-1:b]) for a, b in ranges)
        assert selected == (RUN / (name + ".log")).read_bytes()
    assert set(info["lines"]) == {"lean", "g20", "r34", "r78", "r917", "r18", "r1921", "cont", "fields", "scope", "chronicle", "sharedrun", "frontier", "slotindex", "relay", "runner"}
    print("All retained excerpts match the raw job log byte for byte")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) > 5:
        raise SystemExit("Run python3 -IB verify.py [original-job.log [handoff-dir [math-dir [cancelled-job.log]]]]")
    check_timeout(Path(sys.argv[4]) if len(sys.argv) == 5 else None)
    check(json.loads((RUN / "job.json").read_text()))
    if len(sys.argv) >= 2:
        check_original(Path(sys.argv[1]))
    if len(sys.argv) >= 3:
        folder = Path(sys.argv[2]).resolve()
        assert check_hashes(HERE / "input.sha256", folder) == 6
        assert check_hashes(folder / "SHA256SUMS", folder) == 5
        print("Verified six frozen public inputs and the nested manifest")
    if len(sys.argv) >= 4:
        assert check_hashes(HERE / "math.sha256", Path(sys.argv[3]).resolve()) == 8
        print("Verified eight public reference files by content")
