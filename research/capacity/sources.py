"""Verify local pinned objects, without lazy network fetch."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

R = Path(__file__).resolve().parents[2]
BASE = "2f75acb1cbff22f880ac4d61d8a7c2471aa1c56b"
MATH = "806f60d020e53120e5c47ceae3738b72d0e0cd1f"
LCA = "d00f7a3f72add414946a770724993a7ca4ad2f58"
P = "proofs/lean/juris_lean/"
L = "research/math-verify/lean/"


def scan(tree, commit, names, compare_working=False):
    hashes = {}
    for path in names:
        data = subprocess.check_output(["git","-C",str(tree),"show",commit+":"+path],
                                       env=dict(os.environ,GIT_NO_LAZY_FETCH="1"))
        if compare_working and data != (tree/path).read_bytes():
            raise ValueError("changed input: "+path)
        hashes[path] = hashlib.sha256(data).hexdigest()
    return dict(commit=commit,files=hashes)


def main(lca,math):
    frozen = ["ner/viterbi.ts","ner/REFERENCE.md","ner/results/tune/manifest.json",
              "ner4/REPORT.md","ner4/results/receipts.zip","ner4/results/diagnosis.json",
              "ner4/results/blind/summary.json","ner4/review/pending.jsonl",
              *["ner4/results/"+k+"/manifest.json" for k in ["lex-8","long-8","wide-8"]]]
    math_files = [P+"lean-toolchain"] + [P+"JurisLean/"+x+".lean" for x in [
        "Candidates/SourceRepresentation20261027","Candidates/Final20261021/Representation",
        "Candidates/U06_4ConditionalInformation20261031","Candidates/LearningRisk20261027",
        "Candidates/LearningFiniteClass20261027","FullMath/Representation/FiniteCertificates",
        "TrainedDecisionRealization","Mandate/ReLUApprox","Mandate/ReLUFamily",
        "Genealogy/TSpectrum/Batch2","Genealogy/TSpectrum/Batch4","UnifiedOntology2026/V16UnifiedKernel"]]
    upstream = [L+"AnonMathVerify/DistillationBound.lean",L+"build.log",L+"lean-toolchain",
                "research/distillation/20261129_蒸馏线施工方案-v1.md",
                "research/distillation/20261124_数学产出3-模型精简提效方案.md"]
    return {"frozen":scan(R,BASE,frozen,True),"LCA":scan(lca,LCA,upstream,True),
            "legal-math-modeling":scan(math,MATH,math_files)}


if __name__=="__main__":
    print(json.dumps(main(*map(Path,sys.argv[1:])),ensure_ascii=False,sort_keys=True,indent=2))
