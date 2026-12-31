"""Verify locally. Optional argument is a private directory of full, original job logs."""
import ast
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import sys

assert __debug__ and len(sys.argv) <= 2
here = Path(__file__).resolve().parent
ci = here/"ci"
root = here.parents[2]
v = root/"research/trajectory_verification"
digest = lambda b: hashlib.sha256(b).hexdigest()
read = lambda p: json.loads(p.read_bytes())
jobs, run, segments = map(read,[ci/"jobs.json",ci/"run.json",ci/"segments.json"])
old, ref = read(here/"prior.json"), read(here.parent/"verified-prefix.json")
assert run["head_sha"] == ref["commit"] == "1246459fb66f89721f594ce80b4460276156cd97"
assert str(run["id"]) == ref["run"] == "53021389191" and run["conclusion"]=="success"
assert run["head_branch"]=="research/trajectory-controlled-candidate" and run["event"]=="push"
assert ref["artifact"] == "8f9efcae45683e5ed2a6a01949fd4053b4174d4e282303a640804b503c0b4884"
assert sum(len(j["steps"]) for j in jobs)==34 and all(s["conclusion"]=="success" for j in jobs for s in j["steps"])
assert len(jobs)==len(segments)==4 and {str(j["id"]) for j in jobs}==set(segments)
code = (ci/"code.sha256").read_text().splitlines()
assert len(code)==9
for row in code:
    d,path = row.split("  ",1)
    assert digest((root/path).read_bytes())==d

logs = {}
for j in jobs:
    assert j["conclusion"]=="success" and j["head_sha"]==ref["commit"] and j["run_id"]==run["id"]
    key = str(j["id"])
    data = (ci/"logs"/(key+".log")).read_bytes()
    seg = segments[key]
    ids = seg["lines"]
    assert ids==sorted(set(ids)) and ids[0]>0 and len(data.splitlines())==len(ids)
    if len(sys.argv)==2:
        raw = (Path(sys.argv[1])/(key+".log")).read_bytes()
        assert digest(raw)==seg["sha256"] and len(raw)==seg["bytes"]
        lines = raw.splitlines(keepends=True)
        assert data==b"".join(lines[i-1] for i in ids)
        assert b"sorryAx" not in raw and b"##[error]" not in raw
    logs[j["name"]] = [l.split(" ",1)[1] for l in data.decode().splitlines()]

stages = ["frozen-a",*(v/"ci/stages").read_text().split()]
fresh = ["langattn","language"]
assert len(stages)==20 and stages[-2:]==fresh
assert set(logs)=={"build","verify-a",*(f"fresh ({g})" for g in fresh)}
build,end = logs["build"],logs["verify-a"]
for marker in ("Cache hit for: ","Cache restored from key: "):
    assert marker+"approved-a-"+old["artifact"] in build
[reused] = [l for l in build if l.startswith("A_PREFIX_REUSED ")]
assert reused.startswith("A_PREFIX_REUSED 18 ") and ast.literal_eval(reused.split(" ",2)[2])==old
assert "Cache saved with key: approved-a-"+ref["artifact"] in end
assert "A_VERIFIED_PREFIX "+json.dumps(ref,sort_keys=True) in end
assert f'A_BATCH_OK {ref["commit"]} 20 2582 {ref["audit"]}' in end
cover = [line.split() for line in end if line.startswith("A_COVER ")]
assert [c[1] for c in cover]==stages and [c[6] for c in cover]==["retained"]*18+["fresh"]*2
last = (here.parent/"p8/ci/logs/164167785636.log").read_text().splitlines()
older = [line.split()[1:] for line in last if " A_COVER " in line]
assert [row[:6] for row in older]==[row[:6] for row in cover[:18]]
assert "A_VERIFIED_PREFIX "+json.dumps(old,sort_keys=True) in [s.split(" ",1)[1] for s in last]
assert cover[17][4:6]==[old["key"],old["audit"]] and cover[19][4:6]==[ref["key"],ref["audit"]]

file_hashes = {}
for line in (ci/"outputs.sha256").read_text().splitlines():
    d, file = line.split("  ", 1)
    assert file not in file_hashes
    file_hashes[file] = d
assert file_hashes == {"outputs/"+r[2]+".out":r[5] for r in cover}

def names(raw):
    ids = []
    for row in re.sub(r",\n\s+",", ",raw.decode()).splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",row)
        assert match, row
        if match[2]:
            assert set(match[2].split(", ")) <= {"Classical.choice","Quot.sound","propext"}
        ids.append(match[1])
    assert len(ids)==len(set(ids))
    return ids

audit = (root/"research/trajectory_controlled/rectified/local-axioms.txt").read_bytes()
for key in "g20 r34 r78 r917 r18 r1921 continuation fields scope chronicle sharedrun frontier slotindex relay".split():
    piece = "continuation/field-axioms.txt" if key=="fields" else key+"/additional-axioms.txt"
    audit += (here.parent/piece).read_bytes()
for key in ("p8core","p8state","p8rules"):
    audit += (here.parent/"p8/ci"/(key+".txt")).read_bytes()
assert len(names(audit))==old["count"]==2551 and digest(audit)==old["audit"]
modules = []
for g, row, count in zip(fresh,cover[-2:],[20,11],strict=True):
    script = (v/(g+".sh")).read_text()
    expected = []
    for m in re.search(r"^mods=\(([\w ]+)\)$",script,re.M)[1].split():
        modules.append(m)
        text = (v/g/(m+".lean")).read_text()
        expected += [m+"."+n for n in re.findall(r"^theorem (\S+)",text,re.M)]
    extra = (ci/(g+".txt")).read_bytes()
    assert len(expected)==count and names(extra)==expected
    audit += extra
    assert digest(audit)==row[5]
    target = row[2]
    assert target==row[3] and target+".out: OK" in build
    assert f"A_{g.upper()}_AUDIT {len(names(audit))} {count} {row[5]}" in build
    proof = logs[f"fresh ({g})"]
    assert proof.count(f"replaying {target} with --fresh")==proof.count(f"A_{g.upper()}_FRESH_OK")==1
    [record] = [ast.literal_eval(l.split(" ",1)[1]) for l in proof if l.startswith("A_RECEIPT ")]
    assert record==dict(gate=g,commit=ref["commit"],run=ref["run"],key=row[4],artifact=ref["artifact"],
                        build_attempt=1,replay_attempt=1)
assert len(modules)==len(set(modules))==4
assert sorted(s[9:] for s in build if s.startswith("Checking "))==sorted(modules)
assert len(names(audit))==ref["count"]==2582 and len(audit)==191650
assert digest(audit)==ref["audit"]=="39a54f5a4df2401ed2e53dc91e938614dc6bec4521994de1fe47acd0e05f42fb"
print("9 source files, 18 retained gates, 4 added modules, 2 fresh receipts, 2551+31 declarations")
print("Cumulative bytes and SHA256",len(audit),digest(audit))
print("Raw log bytes",sum(s["bytes"] for s in segments.values()))
intervals = [(dt.datetime.fromisoformat(j["started_at"].replace("Z","+00:00")),
              dt.datetime.fromisoformat(j["completed_at"].replace("Z","+00:00"))) for j in jobs]
wall = max(e for s,e in intervals)-min(s for s,e in intervals)
print("Elapsed job span and sum of job seconds",int(wall.total_seconds()),sum(int((e-s).total_seconds()) for s,e in intervals))
