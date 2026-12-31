"""Test the published incremental selector on the exact accepted CI archive."""
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[2]
ref = json.loads((here.parent / "verified-prefix.json").read_text())
os.environ.update(GITHUB_SHA=ref["commit"], GITHUB_RUN_ID=ref["run"], GITHUB_RUN_ATTEMPT="1")
spec = importlib.util.spec_from_file_location("batches", root / "research/trajectory_verification/ci/batches.py")
b = importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)
b.PACK = Path(sys.argv[1]).resolve()
rows = b.sources()
assert __debug__ and len(rows) == 15 and rows[-1]["key"] == ref["key"]
assert b.digest(b.PACK.read_bytes()) == ref["artifact"] and b.accepted(ref)
print("Verified published digest, source key and previous public run")

# Missing cache or non-exact hit must never restore any compiled prefix.
with tempfile.TemporaryDirectory() as d:
    os.environ["EXACT_HIT"] = "false"
    assert b.restore(Path(d), rows) == 0 and not list(Path(d).iterdir())
    try:
        b.unpack(Path(d), "0"*64)
    except SystemExit as exc:
        assert str(exc) == "Rejected: archive digest"
    else:
        raise AssertionError("wrong artifact accepted")
print("Non-exact hit not used, wrong digest rejected")

# Controlled mismatches, not additional GitHub runs. One changed group
# invalidates every later cumulative audit but leaves earlier imports alone.
os.environ["EXACT_HIT"] = "true"
for n in range(15):
    changed = rows.copy()
    changed[n] = dict(changed[n], key="0"*64)
    k = b.prefix(rows, changed)
    assert k == n
    plan = b.matrix(dict(rows=changed, retained=k))
    assert sorted(plan) == sorted(r["gate"] for r in rows[max(1,n):])
print("15/15 single-key mismatches scheduled the exact cumulative suffix")

for n in [15, 14, 13]:
    changed = rows.copy()
    if n < len(rows):
        changed[n] = dict(changed[n], key="0"*64)
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        assert b.restore(tmp, changed) == n
        for i, row in enumerate(rows[1:], 1):
            for mod in [row["target"], *row["mods"]]:
                assert (tmp/(mod+".olean")).is_file() == (i < n)
        print("retained", n, "jobs", b.matrix(dict(rows=changed, retained=n)))
print("No suffix objects survived the two partial restores")

# Replay the final gate against actual matrix receipts in a temporary folder.
# Route only receipt paths into the sandbox. Resolve the code tree from Git.
import ast
import subprocess

os.environ["EXPECTED"] = ref["artifact"]
with tempfile.TemporaryDirectory() as d:
    sandbox = Path(d)
    receipts = sandbox/"receipts"
    receipts.mkdir()
    for path in (here/"logs").glob("*.log"):
        for line in path.read_text().splitlines():
            if " A_RECEIPT " not in line:
                continue
            data = ast.literal_eval(line.split(" A_RECEIPT ")[1])
            f = receipts/("fresh-"+data["gate"])
            f.mkdir()
            (f/"receipt.json").write_text(json.dumps(data))
    assert len(list(receipts.iterdir())) == 14
    # Run the unmodified gate in a disposable checkout at the code commit.
    # These Git objects are already present in the evidence checkout.
    (sandbox/"code").mkdir()
    code = sandbox/"code"
    subprocess.run(["git","clone","--quiet","--no-checkout","--local",root,code],check=True)
    subprocess.run(["git","checkout","--quiet","--detach",ref["commit"]],cwd=code,check=True)
    (code/"receipts").symlink_to(receipts, target_is_directory=True)
    (code/"batch.tar.zst").symlink_to(b.PACK)
    def check(expected):
        p = subprocess.run([sys.executable,"-IB",code/"research/trajectory_verification/ci/batches.py","finish"],
                           cwd=code,capture_output=True,text=True)
        if expected is None:
            assert p.returncode == 0 and "A_BATCH_OK " in p.stdout, p.stderr
        else:
            assert p.returncode and p.stderr.strip() == "Rejected: "+expected, p.stderr
    check(None)
    f = receipts/"fresh-relay"/"receipt.json"
    old = json.loads(f.read_text())
    for field, val in [("commit", "0"*40),("run","0"),("key","0"*64),("artifact","0"*64),
                       ("replay_attempt",2),("gate","frontier")]:
        f.write_text(json.dumps(dict(old,**{field:val})))
        check("wrong replay receipt")
    f.write_text(json.dumps(old))
    (f.parent/"duplicate").touch()
    check("ambiguous receipt")
    f.parent.rename(sandbox/"hold")
    check("missing or extra batch")
print("Original receipts accepted, six mismatches, duplicate and missing batch rejected")
