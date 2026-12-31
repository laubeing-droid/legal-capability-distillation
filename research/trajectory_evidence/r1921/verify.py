"""Check the published mathematical receipts offline. No network or Lean execution."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RUN = HERE / "52936655201"
HEAD = "d64e72b538dabb1f0a66c4ea47fa5407620b146c"
STAGES = (1064, 1120, 1211, 1312, 1383, 1477, 1677, 1776, 1899)
MODULES = ('Watch19', 'Register19', 'Seal19', 'Core20', 'Dock20', 'Read20', 'Review20', 'Guard21', 'Permit21', 'Factor21', 'Portfolio21', 'Limits21', 'Choice20')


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
    assert job["head_sha"] == HEAD and job["id"] == 163892370802
    assert job["status"] == "completed" and job["conclusion"] == "success"
    assert str(job["run_id"]) == RUN.name
    assert len(job["steps"]) == 12 and all(s["conclusion"] == "success" for s in job["steps"])
    assert check_hashes(HERE / "code.sha256", ROOT) == 16
    assert (HERE / "local-fresh.log").read_text().strip() == "replaying Review1921 with --fresh"
    assert len((HERE / "input.sha256").read_text().splitlines()) == 6
    check_hashes(HERE / "SHA256SUMS", HERE)
    assert digest((HERE / "input.sha256").read_bytes()) == "f7a0289e78d5ed0d2e41294e764c6e1cfd9ff97d82b40dfb68fb821bd210e2ec"
    checks = []
    for note in sorted(HERE.glob("review-*.md")):
        blocks = re.findall(rb"^```lean\n(.*?)^```", note.read_bytes(), re.S | re.M)
        for i, block in enumerate(blocks, 1):
            checks.append(f"{note.name} {i} {digest(block)} 0 0")
    assert len(checks) == 4 and checks == (HERE / "review-check.txt").read_text().splitlines()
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
              (HERE / "additional-axioms.txt").read_bytes())
    full = b"".join(pieces)
    assert digest(b"".join(pieces[:-1])) == "8a20b6e8bd35af7ff820f70e7ce258b84cb2fdc1d1da0588641aae91a5a1c474"
    assert digest(full) == "23758706c9eb978436a4865508f338a5d55cf27cb0ccaa62913e9949aa4db7a9"
    expected = []
    for module in MODULES:
        src = ROOT / f"research/trajectory_verification/r1921/{module}.lean"
        for name in re.findall(r"^theorem (\S+)", src.read_text(), re.M):
            expected.append(f"{module}.{name}")

    raw = [(RUN / f"{k}.log").read_bytes() for k in ("lean", "g20", "r34", "r78", "r917", "r18", "r1921")]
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
              b"replaying Review1921 with --fresh", b"A_R1921_FRESH_OK"):
        assert m in out, m
    assert not re.search(rb"(sorryAx|: warning|: error|##\[error\])", out)
    names, prefix = [], b""
    for piece, n, i in zip(pieces, STAGES, (0, 0, 0, 1, 2, 3, 4, 5, 6)):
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
    assert names[1776:] == expected and len(expected) == 123
    assert "Closure20.draftWitnessRejected20" in names
    assert "Closure20.compiledMiniTransformerWhiteBoxClosureWitness20" not in names
    print("Verified staged declarations and retained kernel receipts")


def check_original(path):
    raw = path.read_bytes()
    info = json.loads((RUN / "segments.json").read_text())
    assert len(raw) == info["bytes"] and digest(raw) == info["sha256"]
    assert b"6d5fdd2299bc20c2b615e61edb16843e751e1ad9c741ee083bafcd85b35368e3" in raw
    lines = raw.splitlines(keepends=True)
    for name, ranges in info["lines"].items():
        assert name in {"lean", "g20", "r34", "r78", "r917", "r18", "r1921", "runner"}
        assert all(1 <= a <= b <= len(lines) for a, b in ranges)
        selected = b"".join(b"".join(lines[a-1:b]) for a, b in ranges)
        assert selected == (RUN / (name + ".log")).read_bytes()
    assert set(info["lines"]) == {"lean", "g20", "r34", "r78", "r917", "r18", "r1921", "runner"}
    print("All retained excerpts match the raw job log byte for byte")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) > 3:
        raise SystemExit("Run python3 -IB verify.py [original-job.log [handoff-dir]]")
    check(json.loads((RUN / "job.json").read_text()))
    if len(sys.argv) >= 2:
        check_original(Path(sys.argv[1]))
    if len(sys.argv) == 3:
        folder = Path(sys.argv[2]).resolve()
        assert check_hashes(HERE / "input.sha256", folder) == 6
        assert check_hashes(folder / "SHA256SUMS", folder) == 5
        print("Verified six frozen public inputs and the nested manifest")
