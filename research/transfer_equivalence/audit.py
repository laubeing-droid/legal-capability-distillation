"""Read-only cross-check of archived compiler output, annotations and declarations."""
import hashlib
import json
import re
from pathlib import Path

base = Path(__file__).resolve().parent
read = lambda name: (base / name).read_text(encoding="utf-8")
meta = json.loads(read("ci-job.json"))
assert meta["conclusion"] == "success" and meta["name"] == "equivalence"
assert len(meta["steps"]) == 8 and all(step["conclusion"] == "success" for step in meta["steps"])
assert meta["head_branch"] == "research/conditional-transfer"
parts = json.loads(read("ci-annotations.json"))
assert [p["title"] for p in parts] == [f"Equivalent audit {i:02d}" for i in range(len(parts))]
prefix = "".join(p["message"] + "\n" for p in parts)
body = read("ci-axioms.txt")
assert prefix and body.startswith(prefix)
old = read("../transfer_contract/ci-axioms.txt")
assert body.startswith(old)
names = lambda s: re.findall(r"^'([^']+)'", s, re.M)
mods = re.search(r"^modules=\((.*)\)$", read("check.sh"), re.M)[1].split()
expected = names(old)
assert len(expected) == 570
assert {p.stem for p in base.glob("*.lean")} == set(mods)
for module in mods:
    source = read(module + ".lean")
    expected += [module + "." + n for n in re.findall(r"^theorem (\w+)", source, re.M)]
assert names(body) == expected and len(expected) == len(set(expected))
assert names(body)[-1] == "Closure18.joint"
# The retained conclusion is a literal suffix, not merely a similarly named lemma.
def inherited(source):
    start = source.index("    Issue17.Accounted")
    return source[start:source.index(" := by\n  let q := machine", start)]

assert inherited(read("Closure18.lean")) == inherited(read("../transfer_contract/Closure17.lean"))
deps = set()
for line in re.sub(r",\n\s+", ", ", body).splitlines():
    parsed = re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
    assert parsed, line
    if parsed[1]:
        deps.update(parsed[1].split(", "))
assert deps <= {"propext", "Classical.choice", "Quot.sound"}
raw = read("ci-lean.log")
assert "Lean (version 4.30.0," in raw and "sorryAx" not in raw
untimed = re.sub(r"^\d{4}-\d\d-\d\dT\S+Z ", "", raw, flags=re.M)
assert body in untimed.split("##[notice]")[0]
assert body in untimed.replace("##[notice]", "").split("'Closure18.joint'", 1)[1]
assert untimed.replace("##[notice]", "").count(body) == 2
assert untimed.endswith(f"Checked {len(expected)} declarations.\n")
assert not re.search(r"^\w+\.lean:\d+:\d+: (error|warning):", untimed, re.M)
print(meta["head_sha"], meta["run_id"], meta["id"])
print(len(mods), len(expected), len(expected)-570, sorted(deps))
print(hashlib.sha256(body.encode()).hexdigest())
