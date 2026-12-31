"""Replay cache selection offline on both archived batch.tar.zst files.

Run from this evidence revision with the P8 source commit available locally.
No checkout changes, network access, proof compilation or new CI run.
"""
import importlib.util
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CODE = "751686babfd75b71932ac95f7489903b84bc89d3"
REPO = "https://github.com/laubeing-droid/legal-capability-distillation"
V = Path("research/trajectory_verification")


def read(path):
    return json.loads(path.read_bytes())


def archived(ref, run):
    # A recorded status replaces only the online precondition in this test.
    # The excerpts do not contain the live API's head_repository object.
    return (str(run["id"]) == ref["run"] and run["head_sha"] == ref["commit"]
            and run["html_url"] == REPO + "/actions/runs/" + ref["run"]
            and run["event"] == "push" and run["status"] == "completed"
            and run["conclusion"] == "success"
            and run["head_branch"] == "research/trajectory-controlled-candidate"
            and run["path"] == ".github/workflows/trajectory-proof.yml")


def exercise(tmp, old, new):
    repo = tmp / "scratch"
    sp.run(["git", "clone", "--local", "--shared", "--quiet", "--no-checkout",
            ROOT, repo], check=True)

    def git(*args, data=None):
        return sp.check_output(["git", *args], cwd=repo, input=data)

    # Use only the disposable repository's refs, objects, index and files.
    git("update-ref", "--no-deref", "HEAD", CODE)
    git("read-tree", CODE)
    git("checkout-index", "-z", "--stdin", data=git("ls-files", "-z", "--", V))
    now = HERE.parent / "verified-prefix.json"
    prior = HERE / "prior.json"
    assert read(now)["commit"] == CODE, "Use the P8 evidence checkout with its verified prefix"
    os.environ.update(GITHUB_SHA=CODE, GITHUB_RUN_ID=read(now)["run"], GITHUB_RUN_ATTEMPT="1")
    spec = importlib.util.spec_from_file_location("batches", repo / V / "ci/batches.py")
    b = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(b)
    baseline = b.sources()
    assert len(baseline) == 18

    cases = [(None, baseline, 18)]
    for n, path in [(15, "p8core/Mat8Calc.lean"), (16, "p8state/P8Messages.lean"),
                    (17, "p8rules/BranchRules.lean"), (14, "relay/GroupReuse.lean")]:
        # Change actual bytes, never a supplied key. Every case has the same parent.
        src = repo / V / path
        original = src.read_bytes()
        src.write_bytes(original + b"\n-- isolated dependency test\n")
        git("add", "--", V / path)
        tree = git("write-tree").decode().strip()
        revision = git("-c", "user.name=Offline", "-c", "user.email=test@example.invalid",
                       "commit-tree", tree, "-p", CODE, "-m", "Disposable cache test")
        git("update-ref", "--no-deref", "HEAD", revision.strip().decode())
        assert git("diff", "--name-only", CODE, "HEAD").decode().splitlines() == [str(V / path)]
        changed = b.sources()
        assert b.prefix(baseline, changed) == n
        assert all(a["key"] != z["key"] for a, z in zip(baseline[n:], changed[n:]))
        cases.append((path, changed, n))
        git("update-ref", "--no-deref", "HEAD", CODE)
        git("read-tree", CODE)
        src.write_bytes(original)
    assert b.sources() == baseline

    print("OFFLINE selector replay on two real archives. Archived status replaces the API check.")
    print("Synthetic one-file edits test invalidation only. They are not approved builds.")
    for pack, pin, status, size in [
        (old, prior, HERE.parent / "ci-batches/run.json", 15),
        (new, now, HERE / "ci/run.json", 18),
    ]:
        b.PACK, b.PIN = pack, pin
        ref = b.pin()
        run = read(status)
        assert archived(ref, run), "Missing or unsuccessful archived run"
        with tempfile.TemporaryDirectory(dir=tmp) as d:
            meta = b.unpack(Path(d), ref["artifact"])
            assert b.approval(meta, ref["artifact"]) == ref
            assert meta["rows"] == baseline[:size] and b.audit(Path(d), meta["rows"]) == ref["count"]
            if size == 18:
                assert meta["retained"] == 15 and meta["prior"] == read(prior)
                assert b.matrix(meta) == ["p8core", "p8state", "p8rules"]
        print("archive", size, ref["run"], ref["artifact"], "recorded prefix", meta["retained"])
        with patch.object(b, "accepted", lambda r: r == ref and archived(r, run)):
            os.environ["EXACT_HIT"] = "false"
            with tempfile.TemporaryDirectory(dir=tmp) as d:
                assert b.restore(Path(d), baseline) == 0 and not list(Path(d).iterdir())
            os.environ["EXACT_HIT"] = "true"
            for path, rows, first in cases:
                with tempfile.TemporaryDirectory(dir=tmp) as d:
                    out = Path(d)
                    n = b.restore(out, rows)
                    assert n == min(size, first)
                    jobs = b.matrix(dict(rows=rows, retained=n))
                    assert sorted(jobs) == (sorted(r["gate"] for r in rows[n:]) or ["retained"])
                    for i, row in enumerate(baseline[1:], 1):
                        names = [m + ".olean" for m in row["mods"]]
                        names += [row["target"] + ext for ext in (".olean", ".lean", ".out")]
                        assert all((out / name).is_file() == (i < n) for name in names)
                    print(path or "unchanged", "kept", n, "redo", 18 - n, "matrix", *jobs)
    print("Both non-exact hits bypassed. All retained and removed files checked.")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit("Use python3 -IB cache.py PRIOR_ARCHIVE P8_ARCHIVE")
    for key in list(os.environ):
        if key.startswith("GIT_"):
            del os.environ[key]
    os.environ.update(GIT_ALLOW_PROTOCOL="file", GIT_CONFIG_NOSYSTEM="1",
                      GIT_CONFIG_GLOBAL=os.devnull, GIT_NO_LAZY_FETCH="1")
    with tempfile.TemporaryDirectory() as work:
        exercise(Path(work), *(Path(a).resolve(strict=True) for a in sys.argv[1:]))
