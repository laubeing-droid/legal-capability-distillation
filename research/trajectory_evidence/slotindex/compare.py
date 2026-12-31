"""Compare two Lean merge routes, their meter and independent Python results."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

QUERY = """import RouteCharge
open ActionBank BatchCases
def letters : List Event :=
  [firstTry,other,{firstTry with serial := 2},{firstTry with key := j},
   {firstTry with key := {k with seq := 3}},{firstTry with valid := false},
   {firstTry with op := .offer j 9 4},{firstTry with overhead := 2}]
def encode (ans : Option (List Event)) : IO Nat := do
  let some xs := ans | return 0
  let mut code := 1
  for e in xs do
    let i := letters.findIdx fun z => decide (z = e)
    if i >= letters.length then throw (IO.userError "new event")
    code := code*10+i+1
  return code
#eval show IO Unit from do
  for m in List.range 4 do
    for n in List.range (8^m) do
      let xs := (List.range m).map fun i => letters[n / 8^(m-1-i) % 8]?.getD firstTry
      for cut in List.range (m+1) do
        let a := xs.take cut
        let b := xs.drop cut
        for lim in List.range 5 do
          let old := EventOrder.close lim a b
          let new := SlotOrder.close lim a b
          let metered := (SlotMeter.run (RouteCharge.table 1) lim a b).1
          if old != new || new != metered then throw (IO.userError "different result")
          IO.println (String.intercalate "," ([m,n,cut,lim,← encode new].map toString))
""".encode()


def main():
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("python3 -IB compare.py BUILD")
    build = Path(sys.argv[1]).resolve()
    here = Path(__file__).resolve().parent
    lean = os.getenv("LEAN_BIN", "lean")
    env = dict(os.environ, LEAN_PATH=str(build))
    assert b"version 4.30.0," in subprocess.check_output([lean, "--version"], cwd=build, env=env)
    expected = subprocess.check_output([sys.executable, "-IB", str(here / "check_join.py")])
    actual = subprocess.run([lean, "-j2", "--stdin"], input=QUERY, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, cwd=build, env=env)
    assert actual.returncode == 0, actual.stdout[:1024]
    groups = [[0, 0] for _ in range(4)]
    inversions = repeats = shared = 0
    for i, (a, b) in enumerate(zip(expected.splitlines(), actual.stdout.splitlines(), strict=True)):
        assert a == b, (i, a, b)
        length, number, cut, _, code = map(int, a.split(b","))
        groups[length][int(code != 0)] += 1
        if code:
            digits = [(number // 8**j) % 8 for j in reversed(range(length))]
            serials = [x if x < 3 else 0 for x in digits]
            inversions += int(serials != sorted(serials))
            repeats += int(len(set(digits)) != length)
            shared += int(bool(set(digits[:cut]) & set(digits[cut:])))
    assert len(expected.splitlines()) == 11285 and expected == actual.stdout
    assert (inversions, repeats, shared) == (234, 186, 66)
    print("Lean 4.30.0 and Python, rows 11285, fields 5")
    print("query", sha256(QUERY).hexdigest())
    print("csv", len(expected), sha256(expected).hexdigest())
    print("length reject pass")
    for m, counts in enumerate(groups):
        print(m, *counts)
    print("total", *map(sum, zip(*groups, strict=True)))
    print("success with inversion, repeat, cross-replica repeat", inversions, repeats, shared)


if __name__ == "__main__":
    main()
