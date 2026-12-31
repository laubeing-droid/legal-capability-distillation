"""One build, parallel original fresh targets, exact receipts."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile
import urllib.request

CI = Path(__file__).resolve().parent
V = CI.parent
ROOT = V.parents[1]
PIN = ROOT / "research/trajectory_evidence/verified-prefix.json"
PACK = ROOT / "batch.tar.zst"
FROZEN = "capacity controlled trajectory_controlled transfer_compact transfer_contract transfer_equivalence transfer_math transfer_refinement transfer_sparse transfer_unified".split()
BASE = "joined r34 r78 r917 r18 r1921 continuation fields scope chronicle sharedrun frontier slotindex relay".split()
BASE_AUDIT = "9ef346a015cde31a01969633876c1bdfb6dd250342f5a2bab9f605c7d7122a5f"
SHA = os.environ["GITHUB_SHA"]
RUN = os.environ["GITHUB_RUN_ID"]
ATTEMPT = int(os.environ["GITHUB_RUN_ATTEMPT"])


def require(ok, msg):
    if not ok:
        raise SystemExit("Rejected: " + msg)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def output(k, v):
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        print(f"{k}={v}", file=f)


def pin():
    if not PIN.exists():
        return None
    rec = json.loads(PIN.read_text())
    require(re.fullmatch("[0-9a-f]{64}", rec["artifact"]), "invalid approval digest")
    require(re.fullmatch("[0-9]+", rec["run"]) and re.fullmatch("[0-9a-f]{40}", rec["commit"]), "invalid source")
    return rec


def accepted(ref):
    # The reviewed pin binds the digest to the published log. Independently
    # confirm the original run using only public metadata. Fail cold on outage.
    repo = "laubeing-droid/legal-capability-distillation"
    url = "https://api.github.com/repos/" + repo + "/actions/runs/" + ref["run"]
    try:
        with urllib.request.urlopen(url, timeout=15) as response:
            r = json.load(response)
    except (OSError, ValueError):
        print("A_NO_PRIOR_STATUS: cold verification")
        return False
    return (str(r["id"]) == ref["run"] and r["head_sha"] == ref["commit"] and
            r["status"] == "completed" and r["conclusion"] == "success" and
            r["head_repository"]["full_name"] == repo and r["event"] == "push" and
            r["head_branch"] == "research/trajectory-controlled-candidate" and
            r["path"] == ".github/workflows/trajectory-proof.yml")


def tree(*paths):
    return sp.check_output(["git", "ls-tree", "HEAD", "--", *[str(f.relative_to(ROOT)) for f in paths]], cwd=ROOT)


def sources():
    # Generated audits import the preceding audit. The key covers that
    # entire closure even if a business module uses only a subset.
    gates = (CI / "stages").read_text().split()
    require(gates[:len(BASE)] == BASE and len(gates) == len(set(gates)), "bad stage order")
    require({p.stem for p in V.glob("*.sh")} == set(gates) | {"frozen-a"}, "unregistered gate")
    dirs = ["g20" if g == "joined" else g for g in gates]
    require({p.name for p in V.iterdir() if p.is_dir()} == set(dirs) | {"ci"}, "unregistered batch")
    key = digest(tree(ROOT / ".github/workflows/trajectory-proof.yml", V / "frozen-a.sh",
                      CI / "batches.py", CI / "runtime.sh", CI / "compile.py",
                      *(ROOT / "research" / n for n in FROZEN)))
    rows = [dict(gate="frozen-a", key=key, target="Amended",
                 audit="55f7fc8fe4fc31ff79ed9638060fae5922fba5f66c1f93fec843c6b6a11850c1")]
    for gate, folder in zip(gates, dirs, strict=True):
        script = V / (gate + ".sh")
        text = script.read_text()
        match = re.search(r"echo '([0-9a-f]{64})  (\w+)\.out' \| sha256sum -c\n"
                          r"leanchecker --fresh -v \2\necho '(A_\w+_FRESH_OK)'\n\Z", text)
        require(match, "fresh contract " + gate)
        key = digest(key.encode() + tree(script, V / folder))
        mods = re.search(r"^mods=\(([\w ]+)\)$", text, re.M)[1].split()
        rows.append(dict(gate=gate, key=key, target=match[2], audit=match[1], marker=match[3], mods=mods))
    require(rows[len(BASE)]["target"] == "ReviewRelay" and rows[len(BASE)]["audit"] == BASE_AUDIT,
            "lost original release")
    require(len({r["target"] for r in rows}) == len(rows), "duplicate replay target")
    return rows


def prefix(old, new):
    n = 0
    for a, b in zip(old, new):
        if a != b:
            break
        n += 1
    return n


def unpack(tmp, expected):
    require(digest(PACK.read_bytes()) == expected, "archive digest")
    sp.run(["tar", "--zstd", "-xf", PACK, "-C", tmp], check=True)
    meta = json.loads((tmp / "manifest.json").read_text())
    (tmp / "manifest.json").unlink()
    return meta


def audit(tmp, rows, partial=False):
    prev = b""
    for row in rows:
        target = row["target"]
        raw = (tmp / (target + ".out")).read_bytes()
        require(digest(raw) == row["audit"] and raw.startswith(prev), "changed audit " + target)
        require((tmp / (target + ".lean")).is_file(), "missing audit source")
        for mod in row.get("mods", []) + ([target] if "mods" in row else []):
            require((tmp / (mod + ".olean")).is_file(), "missing compiled module " + mod)
        if row["target"] == "ReviewRelay":
            require(len(re.findall(rb"^'", raw, re.M)) == 2434, "lost 2434 prefix")
        prev = raw
    names = set()
    for line in re.sub(rb",\n\s+", b", ", prev).splitlines():
        m = re.fullmatch(rb"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        require(m and m[1] not in names, "duplicate or malformed declaration")
        names.add(m[1])
        if m[2]:
            require(set(m[2].split(b", ")) <= {b"propext", b"Quot.sound", b"Classical.choice"}, "unapproved axiom")
    if not partial and pin():
        require(len(names) >= pin()["count"], "truncated declarations")
    return len(names)


def approval(meta, sha):
    last = meta["rows"][-1]
    return dict(commit=meta["commit"], run=meta["run"], artifact=sha,
                key=last["key"], count=meta["count"], audit=last["audit"])


def restore(tmp, rows):
    ref = pin()
    if not ref or os.getenv("EXACT_HIT") != "true" or not accepted(ref):
        return 0
    old = unpack(tmp, ref["artifact"])
    require(approval(old, ref["artifact"]) == ref, "not the approved build")
    n = prefix(old["rows"], rows)
    require(len(rows) >= len(old["rows"]), "truncated approved suite")
    if not n:
        return 0
    for r in old["rows"][n:]:
        for m in r["mods"] + [r["target"]]:
            (tmp / (m + ".olean")).unlink()
        for ext in [".lean", ".out"]:
            (tmp / (r["target"] + ext)).unlink()
    audit(tmp, rows[:n], partial=True)
    return n


def matrix(meta):
    # Longest first, one fresh target per job. Seconds in 53002903875.
    seconds = dict(zip(BASE,
                       [228,185,186,219,198,202,197,194,204,226,239,257,242,247], strict=True))
    todo = [r["gate"] for r in meta["rows"][max(1, meta["retained"]):]]
    return sorted(todo, key=lambda g: -seconds.get(g, 0)) or ["retained"]


def prepare(tmp):
    rows = sources()
    base = ["bash", V / "frozen-a.sh"]
    sp.run(base + ["--inputs-only"], check=True, stdout=sp.DEVNULL)
    n = restore(tmp, rows)
    if n:
        print("A_PREFIX_REUSED", n, pin(), flush=True)
    else:
        # Historical checks include WitnessA and ClosureA fresh.
        proc = sp.run(base, stdout=sp.PIPE)
        sys.stdout.buffer.write(proc.stdout)
        sys.stdout.flush()
        proc.check_returncode()
        dirs = re.findall(r"^Build directory (.+)$", proc.stdout.decode(), re.M)
        require(len(dirs) == 1, "ambiguous build")
        tmp = Path(dirs[0])
    todo = [r["gate"] for r in rows[max(n, 1):]]
    if todo:
        sp.run([sys.executable, "-IB", CI / "compile.py", tmp, *todo], check=True)
    meta = dict(commit=SHA, run=RUN, build_attempt=ATTEMPT, rows=rows, count=audit(tmp, rows),
                retained=n, prior=pin() if n else None)
    (tmp / "manifest.json").write_text(json.dumps(meta, sort_keys=True))
    files = ["manifest.json"] + sorted(str(p.relative_to(tmp)) for p in tmp.rglob("*.olean"))
    for row in rows:
        files += [row["target"] + ext for ext in (".lean", ".out")]
    require(all((tmp / f).is_file() and not (tmp / f).is_symlink() for f in files), "invalid build files")
    sp.run(["tar", "--zstd", "-cf", PACK, "-C", tmp, "--", *files], check=True)
    sha = digest(PACK.read_bytes())
    print("A_BUILT", SHA, RUN, sha, meta["count"], "matrix", matrix(meta))
    output("sha", sha)
    output("matrix", json.dumps(matrix(meta)))


def snapshot(tmp):
    m = unpack(tmp, os.environ["EXPECTED"])
    require((m["commit"], m["run"]) == (SHA, RUN) and 1 <= m["build_attempt"] <= ATTEMPT, "wrong build")
    require(m["rows"] == sources() and m["count"] == audit(tmp, m["rows"]), "different source or audit")
    n = m["retained"]
    require(0 <= n <= len(m["rows"]), "invalid prefix")
    if n:
        require(m["prior"] and m["prior"] == pin(), "unapproved reuse")
    return m


def proof(meta, gate):
    rows = [r for r in meta["rows"] if r["gate"] == gate]
    return dict(gate=gate, artifact=os.environ["EXPECTED"], commit=SHA, run=RUN,
                build_attempt=meta["build_attempt"], key=rows[0]["key"] if rows else None)


def replay(tmp, gate):
    m = snapshot(tmp)
    require(gate in matrix(m), "unexpected target")
    if gate != "retained":
        row = next(r for r in m["rows"] if r["gate"] == gate)
        checker = Path(os.environ["LEAN_BIN"]).with_name("leanchecker")
        sp.run([checker, "--fresh", "-v", row["target"]], cwd=tmp, check=True,
               env={**os.environ, "LEAN_PATH": str(tmp)})
        print(row["marker"])
    else:
        print("A_UNCHANGED_PREFIX_ONLY", m["prior"])
    record = dict(proof(m, gate), replay_attempt=ATTEMPT)
    Path("receipt.json").write_text(json.dumps(record, sort_keys=True))
    print("A_RECEIPT", record)


def finish(tmp):
    m = snapshot(tmp)
    folder = ROOT / "receipts"
    require({p.name for p in folder.iterdir()} == {"fresh-" + g for g in matrix(m)}, "missing or extra batch")
    for gate in matrix(m):
        path = folder / ("fresh-" + gate)
        require(list(path.iterdir()) == [path / "receipt.json"], "ambiguous receipt")
        row = json.loads((path / "receipt.json").read_text())
        attempt = row.pop("replay_attempt")
        require(m["build_attempt"] <= attempt <= ATTEMPT and row == proof(m, gate), "wrong replay receipt")
    for i, row in enumerate(m["rows"]):
        targets = row["target"] if i else "WitnessA,ClosureA"
        print("A_COVER", row["gate"], row["target"], targets, row["key"], row["audit"],
              "retained" if i < m["retained"] else "fresh")
    ref = approval(m, os.environ["EXPECTED"])
    print("A_VERIFIED_PREFIX", json.dumps(ref, sort_keys=True))
    print("A_BATCH_OK", SHA, len(m["rows"]), m["count"], ref["audit"])


if __name__ == "__main__":
    require(sp.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == SHA, "checkout")
    cmd = sys.argv[1]
    if cmd == "pin":
        output("sha", pin()["artifact"] if pin() else "")
    else:
        with tempfile.TemporaryDirectory() as work:
            out = Path(work) / "out"
            out.mkdir()
            if cmd == "prepare":
                prepare(out)
            elif cmd == "replay":
                replay(out, sys.argv[2])
            elif cmd == "finish":
                finish(out)
            else:
                raise SystemExit("unknown command")
