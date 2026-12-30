"""Pin historical local files without fetching Git or LFS objects."""
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
BASE = "f5a29c94401f4fa633f2169b0ff3ca3f1ecffe5b"
OLD = json.loads((ROOT/"research/capacity/sources.json").read_bytes())
LAB = OLD["LCA"]
MATH = OLD["legal-math-modeling"]
PREFIX = "proofs/lean/juris_lean/JurisLean/"
UPSTREAM = ["Candidates/Final20261021/RSI", "Candidates/RSIScopedCondition20261106",
            "Candidates/ProtectedFeedback20261027", "SequentialFeedback",
            "ProposalNoninterference", "UnifiedOntology2026/V16UnifiedKernel",
            "Candidates/LearningRisk20261027", "Mandate/ReLUFamily"]
FILES = ["research/capacity/" + s for s in
         ["Capacity.lean", "REPORT.md", "SHA256SUMS", "sources.json", "verification.txt"]]
FILES += ["ner/REFERENCE.md", "ner/HOST.md", "ner/check_host.ts", "ner/viterbi.ts",
          "ner/results/tensor-index.json", "ner/results/probe.json", "ner4/REPORT.md",
          "ner4/results/host-check.json", "ner4/results/dev/disagreement.json",
          "transfer/README.md", "transfer/assets.json", "b5/field.py", "ranges.py"]


def capture(repo, commit, names, check_tree=False):
    files = {}
    for f in names:
        raw = subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + f],
                                      env=dict(os.environ, GIT_NO_LAZY_FETCH="1",
                                               GIT_LFS_SKIP_SMUDGE="1", GIT_ALLOW_PROTOCOL="file"))
        if check_tree and (repo/f).read_bytes() != raw:
            raise ValueError(f)
        files[f] = sha256(raw).hexdigest()
    return {"commit": commit, "files": files}


def freeze(lca, math):
    lab = capture(lca, LAB["commit"], LAB["files"], True)
    if lab != LAB:
        raise ValueError("LCA baseline")
    math_data = capture(math, MATH["commit"], [PREFIX + s + ".lean" for s in UPSTREAM] +
                        ["proofs/lean/juris_lean/lean-toolchain"])
    for f, digest in math_data["files"].items():
        if MATH["files"].get(f, digest) != digest:
            raise ValueError(f)
    return {"LCA": lab, "legal-math-modeling": math_data,
            "frozen": capture(ROOT, BASE, FILES, True)}


if __name__ == "__main__":
    print(json.dumps(freeze(*map(Path, sys.argv[1:])), indent=2,
                     ensure_ascii=False, sort_keys=True))
