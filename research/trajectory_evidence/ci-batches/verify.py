"""Run in the evidence checkout. Optional argument is the folder of raw job logs named <job>.log."""
import ast
import datetime
import hashlib
import json
import re
import sys
from pathlib import Path

assert __debug__ and len(sys.argv) <= 2
here = Path(__file__).resolve().parent
root = here.parents[2]
v = root / "research/trajectory_verification"
ref = json.loads((here.parent / "verified-prefix.json").read_text())
run = json.loads((here / "run.json").read_text())
jobs = json.loads((here / "jobs.json").read_text())
index = json.loads((here / "segments.json").read_text())
assert run["head_sha"] == ref["commit"] == "ea9493c7bf472319d5eadf4bb098e22b9fb3d8d1"
assert str(run["id"]) == ref["run"] == "53013045564" and run["conclusion"] == "success"
assert run["head_branch"] == "research/trajectory-controlled-candidate" and run["event"] == "push"


def digest(b):
    return hashlib.sha256(b).hexdigest()


for line in (here / "code.sha256").read_text().splitlines():
    h, name = line.split("  ")
    assert digest((root/name).read_bytes()) == h
assert set(index) == {str(j["id"]) for j in jobs}
assert len(jobs) == len(index) == 16
skipped = [s["name"] for j in jobs for s in j["steps"] if s["conclusion"] != "success"]
assert len(skipped) == 1 and "actions/cache/restore@" in skipped[0]
logs = {}
for j in jobs:
    assert j["conclusion"] == "success" and j["head_sha"] == ref["commit"] and j["run_id"] == run["id"]
    i = str(j["id"])
    data = (here / "logs" / (i + ".log")).read_bytes()
    meta = index[i]
    assert meta["lines"] == sorted(set(meta["lines"])) and meta["lines"][0] > 0
    assert len(data.splitlines()) == len(meta["lines"])
    if len(sys.argv) == 2:
        raw = (Path(sys.argv[1]) / (i + ".log")).read_bytes()
        assert digest(raw) == meta["sha256"] and len(raw) == meta["bytes"]
        lines = raw.splitlines(keepends=True)
        assert b"".join(lines[n-1] for n in meta["lines"]) == data
        assert b"sorryAx" not in raw and b"##[error]" not in raw
    logs[j["name"]] = [l.split(" ",1)[1] for l in data.decode().splitlines()]

gates = (v/"ci/stages").read_text().split()
assert len(gates) == 14 and set(logs) == {"build", "verify-a"} | {f"fresh ({g})" for g in gates}
build, summary = logs["build"], logs["verify-a"]
assert "replaying WitnessA with --fresh" in build and "replaying ClosureA with --fresh" in build
assert "A_FROZEN_OUTPUTS_OK 1064 1120 1211" in build
assert "Cache saved with key: approved-a-" + ref["artifact"] in summary
assert "A_VERIFIED_PREFIX " + json.dumps(ref,sort_keys=True) in summary
assert ref["count"] == 2434 and ref["audit"] == "9ef346a015cde31a01969633876c1bdfb6dd250342f5a2bab9f605c7d7122a5f"
assert f'A_BATCH_OK {ref["commit"]} 15 2434 {ref["audit"]}' in summary
cover = [line.split() for line in summary if line.startswith("A_COVER ")]
assert [c[1] for c in cover] == ["frozen-a", *gates]
assert cover[0][2:4] == ["Amended", "WitnessA,ClosureA"] and all(c[6]=="fresh" for c in cover)
assert cover[-1][4:6] == [ref["key"], ref["audit"]]
modules = []
for g, c in zip(gates, cover[1:], strict=True):
    script = (v / (g + ".sh")).read_text()
    modules.extend(re.search(r"^mods=\(([\w ]+)\)$",script,re.M)[1].split())
    target, marker = re.search(r"leanchecker --fresh -v (\w+)\necho '(A_\w+_FRESH_OK)'\n\Z",script).groups()
    assert target == c[2] == c[3] and f"{c[5]}  {target}.out" in script
    assert target+".out: OK" in build
    assert sum(x.startswith(marker.replace("_FRESH_OK","_AUDIT ")) and x.endswith(c[5]) for x in build) == 1
    proof = logs[f"fresh ({g})"]
    assert proof.count(f"replaying {target} with --fresh") == proof.count(marker) == 1
    [line] = [l for l in proof if l.startswith("A_RECEIPT ")]
    row = ast.literal_eval(line.split(" ",1)[1])
    assert row == dict(gate=g, commit=ref["commit"], run=ref["run"], key=c[4], artifact=ref["artifact"],
                       build_attempt=1, replay_attempt=1)
assert len(modules) == len(set(modules)) == 135
assert sorted(l for l in build if l.startswith("Checking ") and l[9:] in modules) == sorted("Checking "+m for m in modules)
print("16 jobs, two frozen fresh targets, 135 distinct module builds, 14 exact fresh receipts, 2434 names",ref["audit"])


def dt(s):
    return datetime.datetime.fromisoformat(s.replace("Z","+00:00"))


intervals = [(dt(j["started_at"]),dt(j["completed_at"])) for j in jobs]
elapsed = (max(t for s,t in intervals) - min(s for s,t in intervals)).total_seconds()
busy = sum((t-s).total_seconds() for s,t in intervals)
times = [(dt(s["started_at"]),dt(s["completed_at"])) for j in jobs for s in j["steps"]
         if s["name"].startswith("Check the exact closure")]
assert len(times)==14
peak = max(sum(a <= t < b for a,b in times) for t,_ in times)
prior = json.loads((here.parent / "relay/53002903875/job.json").read_text())
old = (dt(prior["completed_at"])-dt(prior["started_at"])).total_seconds()
print("Old job seconds, new elapsed seconds, sum of job seconds, peak overlapping replay steps:",old,elapsed,busy,peak)
