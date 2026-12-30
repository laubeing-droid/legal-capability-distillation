"""Offline, standard library only. Verify existing signals, not new model runs."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import json
import math
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def load(name):
    return json.loads((HERE/name).read_bytes())


def main():
    src = load("sources.json")
    frozen = src["frozen"]["files"]
    for path, digest in frozen.items():
        require(sha256((ROOT/path).read_bytes()).hexdigest()==digest,path)
    print("Frozen file hashes:",len(frozen))
    if len(sys.argv) > 1:
        require(len(sys.argv)==3,"expected local LCA and math repo paths")
        files = subprocess.check_output([sys.executable,"-B",str(HERE/"sources.py"),*sys.argv[1:]])
        require(files==(HERE/"sources.json").read_bytes(),"source list")
        print("Pinned Git objects:", sum(len(s["files"]) for s in src.values()))
    else:
        print("Local upstream Git objects skipped. Supply both paths to check.")
    for script, result in [("cut_check","cut_result"),("independent","independent"),("path_check","path_result")]:
        out = subprocess.check_output([sys.executable,"-B",str(HERE/(script+".py"))])
        require(out==(HERE/(result+".json")).read_bytes(),result)
        print(script,sha256(out).hexdigest())
    cert = load("independent.json")
    n = cert["active"]
    event = next(v for v in cert["partition"] if v["epsilon"]=="1/8")
    m, upper = event["code_range"]
    require((n,m,upper)==(910,814,814),"finite geometry")
    D, r = Q(1,64), Q(1,8)
    p = n*D/(m*r)
    require(0 < p < Q(m-1,m),"Fano branch")
    info = m/n*(math.log2(m)+p*math.log2(p)+(1-p)*math.log2(1-p)-p*math.log2(m-1))
    lower = math.ceil(m-n*D/r)
    b = (lower-1).bit_length()
    require(lower==701 and b==(n-1).bit_length()==10,"one-shot bounds")
    print("Uniform mean distance <= 1/64: Fano %.8f bits, codes >= %d, fixed bits = %d"%(info,lower,b))
    row = load("path_result.json")
    smallest = min(row["records"],key=lambda a:Q(a["critical_raw"]))
    require(smallest["id"]=="r4-dev-019" and Q(smallest["critical_raw"])==Q(3270755,33554432),"path")
    require(row["summary"]["runner_up_only_overstates_radius"]==9,"path rankings")
    print("Path radius:",smallest["critical_raw"],"on",smallest["id"])
    proof = (HERE/"Capacity.lean").read_text()
    require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b",proof),"forbidden token")
    print("Proof source static scan only. No Lean compilation in this verification.")
    print("PASS: archived finite certificates only.")


if __name__=="__main__":
    main()
