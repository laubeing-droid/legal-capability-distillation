"""Compare finite evaluation of the public definitions with check_paths.py."""
from hashlib import sha256
import os
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
QUERY = """import TrialCases
open PulseRun PulseCost SeriesChoice RiskValue TrialCases LawfulTree
def pack (q : List (Nat × Bool)) :=
  q.foldl (fun acc e => 4 * acc + 2 * e.1 + e.2.toNat) 1
def amounts (t : Trial) (w : Frontier17.World) (p : Plan) :=
  let h := t.task
  let r := attempt h w p
  let (i, a) := run w p
  let (result, ns) := match r.exit with
    | .issue k => (k, inside h r k)
    | .blocked => (0, [])
    | .short => (3, [])
    | .stale => (4, [])
  let ext := outside h r
  let u := Repair78.sumOf (fun row : Row => keep (row.1, none)) r.rows
  [i, pack a, result, pack r.log, (gate taskCase p w).toNat,
   Repair78.sumOf PathCharge.work ext, Repair78.sumOf PathCharge.evidence ext,
   u, Repair78.sumOf keep r.rows - u, reserve 0 r.rows, laterUses r.rows,
   t.prior.length + r.events.length,
   Repair78.sumOf PathCharge.work ns, Repair78.sumOf PathCharge.evidence ns, price t w r]
def textRow (xs : List Nat) := String.intercalate "," (xs.map toString)
#eval show IO Unit from do
  for flag in [false,true] do
    for (p, n) in (plans taskCase.terms 2).zipIdx do
      let peak := (charges (trial flag 0) p).foldl max 0
      let atCap := trial flag peak
      let below := trial flag (peak - 1)
      let eligible := screen taskCase p && audit atCap p
      let cheaper := screen taskCase p && audit below p
      let riskOK := decide (risk taskCase p taskCase.first <= taskCase.limit)
      for (w, j) in taskCase.first.zipIdx do
        IO.println (textRow ([flag.toNat, n+1, j+1, riskOK.toNat, eligible.toNat,
          cheaper.toNat] ++ amounts atCap w p))
""".encode()


def expected(ref):
    def pack(log):
        value = 1
        for key, bit in log:
            assert key in (0, 1)
            value = 4 * value + 2 * key + int(bit)
        return value

    for restricted in (False, True):
        for idx, plan in enumerate(ref["plans"](2), 1):
            r = ref["evaluate"](idx, plan, restricted, {})
            valid, safe, _ = r.authority.split("/")
            peak = max(r.price)
            assert peak > 0
            for j, world in enumerate(ref["WORLDS"], 1):
                i, log = ref["logical"](plan, world)
                issued, parts = ref["attempt"](plan, world, restricted)
                # In this fixture the only blocked inquiry is the first.
                observed = log if issued is not None else ()
                row = [int(restricted), idx, j, int(safe == "Y"),
                       int(r.threshold is not None and r.threshold <= peak),
                       int(r.threshold is not None and r.threshold <= peak - 1),
                       i, pack(log), issued or 0, pack(observed), int(valid[j-1] == "Y"),
                       *parts, parts.amount]
                assert len(row) == 21
                yield ",".join(map(str, row)) + "\n"


def main():
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Run python3 -IB compare.py BUILD")
    build = Path(sys.argv[1]).resolve()
    assert (build / "ReviewChronicle.olean").is_file()
    ref = runpy.run_path(str(HERE / "check_paths.py"))
    lines = list(expected(ref))
    lean = os.environ.get("LEAN_BIN", "lean")
    env = dict(os.environ, LEAN_PATH=str(build))
    assert b"version 4.30.0," in subprocess.check_output([lean, "--version"], cwd=build, env=env)
    out = subprocess.run([lean, "-j2", "--stdin"], input=QUERY, cwd=build, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert out.returncode == 0, out.stdout[:2000]
    actual = out.stdout.decode().splitlines(keepends=True)
    assert len(lines) == len(actual) == 1616, (len(actual), actual[:3])
    for i, (x, y) in enumerate(zip(lines, actual, strict=True), 1):
        assert x == y, (i, x, y)
    print("lean 4.30.0, python, 404 plan contexts, 1616 rows, 21 fields")
    print("query", sha256(QUERY).hexdigest())
    print("table", len(out.stdout), sha256(out.stdout).hexdigest())


if __name__ == "__main__":
    main()
