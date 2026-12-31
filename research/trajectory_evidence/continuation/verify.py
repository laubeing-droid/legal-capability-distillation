"""Check the published mathematical receipts offline. No network or Lean execution."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RUN = HERE / "52947334696"
HEAD = "48774e837c831d4f183f0fc86687c92c26ef5593"
STAGES = (1064, 1120, 1211, 1312, 1383, 1477, 1677, 1776, 1899, 2000, 2007)
MODULES = ('SeriesWatch', 'ReadSupport', 'AuditTrace', 'CoreRepair', 'LawfulTree', 'RiskValue', 'ObserveValue', 'PolicyDiary', 'FieldGate')


def digest(data):
    return sha256(data).hexdigest()


def check_hashes(manifest, base):
    rows = manifest.read_text().splitlines()
    for line in rows:
        key, name = line.split("  ", 1)
        path = (base / name).resolve()
        assert path.is_relative_to(base) and digest(path.read_bytes()) == key, name
    return len(rows)


def check(job):
    assert job["head_sha"] == HEAD and job["id"] == 163928064136
    assert job["status"] == "completed" and job["conclusion"] == "success"
    assert str(job["run_id"]) == RUN.name
    assert len(job["steps"]) == 14 and all(s["conclusion"] == "success" for s in job["steps"])
    assert check_hashes(HERE / "code.sha256", ROOT) == 14
    assert (HERE / "local-fresh.log").read_text().strip() == "replaying ReviewContinuation with --fresh"
    assert (HERE / "field-fresh.log").read_text().strip() == "replaying ReviewFields with --fresh"
    assert digest((HERE / "math.sha256").read_bytes()) == "5c921119e8cdb12a2e0cf5ab0adeb14ba8f8e621723919398249d829d1e8e7db"
    assert len((HERE / "input.sha256").read_text().splitlines()) == 6
    check_hashes(HERE / "SHA256SUMS", HERE)
    assert digest((HERE / "input.sha256").read_bytes()) == "f7a0289e78d5ed0d2e41294e764c6e1cfd9ff97d82b40dfb68fb821bd210e2ec"
    checks = []
    for note in sorted(HERE.glob("review-*.md")):
        blocks = re.findall(rb"^```lean\n(.*?)^```", note.read_bytes(), re.S | re.M)
        for i, block in enumerate(blocks, 1):
            checks.append(f"{note.name} {i} {digest(block)} 0 0")
    assert len(checks) == 6 and checks == (HERE / "review-check.txt").read_text().splitlines()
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
              (HERE / "additional-axioms.txt").read_bytes(),
              (HERE / "field-axioms.txt").read_bytes())
    full = b"".join(pieces)
    assert digest(b"".join(pieces[:-3])) == "8a20b6e8bd35af7ff820f70e7ce258b84cb2fdc1d1da0588641aae91a5a1c474"
    assert digest(b"".join(pieces[:-2])) == "23758706c9eb978436a4865508f338a5d55cf27cb0ccaa62913e9949aa4db7a9"
    assert digest(b"".join(pieces[:-1])) == "9d42065d1c7ed03a0b8df70076661ef10c51a64a85d5c2f55ebf39fbe3586314"
    assert digest(full) == "4517c6a8dabcb7c8dea94f139674d33a9ca093a0e0f766fad570d60e19d84098"
    expected = []
    for module in MODULES:
        stage = "fields" if module == "FieldGate" else "continuation"
        src = ROOT / f"research/trajectory_verification/{stage}/{module}.lean"
        for name in re.findall(r"^theorem (\S+)", src.read_text(), re.M):
            expected.append(f"{module}.{name}")

    raw = [(RUN / f"{k}.log").read_bytes() for k in ("lean", "g20", "r34", "r78", "r917", "r18", "r1921", "cont", "fields")]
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
              b"replaying ReviewFields with --fresh", b"A_FIELDS_FRESH_OK"):
        assert m in out, m
    assert not re.search(rb"(sorryAx|: warning|: error|##\[error\])", out)
    names, prefix = [], b""
    for piece, n, i in zip(pieces, STAGES, (0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8)):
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
    assert names[1899:] == expected and len(expected) == 108
    assert "Closure20.draftWitnessRejected20" in names
    assert "Closure20.compiledMiniTransformerWhiteBoxClosureWitness20" not in names
    first = HERE / "52946871671"
    before = json.loads((first / "job.json").read_text())
    assert before["head_sha"] == "d3af639af7bf1895437a199a98b2d052cf6686ff"
    assert before["run_id"] == 52946871671 and before["id"] == 163926529797
    assert before["conclusion"] == "success" and len(before["steps"]) == 13
    assert all(s["conclusion"] == "success" for s in before["steps"])
    section = re.sub(rb"^\d{4}-\d\d-\d\dT\S+Z ", b"", (first / "cont.log").read_bytes(), flags=re.M)
    assert pieces[-2] in section and digest(b"".join(pieces[:-1])).encode() in section
    assert b"A_CONT_AUDIT 2000 101 " in section and b"A_CONT_FRESH_OK" in section
    assert b"replaying ReviewContinuation with --fresh" in section
    assert not re.search(rb"(sorryAx|: warning|: error|##\[error\])", section)
    print("Verified staged declarations and retained kernel receipts")


def check_original(path):
    raw = path.read_bytes()
    info = json.loads((RUN / "segments.json").read_text())
    assert len(raw) == info["bytes"] and digest(raw) == info["sha256"]
    assert b"6d5fdd2299bc20c2b615e61edb16843e751e1ad9c741ee083bafcd85b35368e3" in raw
    lines = raw.splitlines(keepends=True)
    for name, ranges in info["lines"].items():
        assert name in {"lean", "g20", "r34", "r78", "r917", "r18", "r1921", "cont", "fields", "runner"}
        assert all(1 <= a <= b <= len(lines) for a, b in ranges)
        selected = b"".join(b"".join(lines[a-1:b]) for a, b in ranges)
        assert selected == (RUN / (name + ".log")).read_bytes()
    assert set(info["lines"]) == {"lean", "g20", "r34", "r78", "r917", "r18", "r1921", "cont", "fields", "runner"}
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
