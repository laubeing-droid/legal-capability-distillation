"""Check all statement scans against an independent Python traversal."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

QUERY = """import CutBill
open CutScan CutBill
def small (b : Nat) : Query Nat :=
  ⟨fun d => decide (d < 4),fun d => d % 4 + 1,fun i => decide (b / 2^i % 2 = 1)⟩
def rate : Price Nat := ⟨fun _ => 1,fun _ i => (i+1)^2⟩
def encode (xs : List (Nat × List Nat)) : Nat :=
  xs.foldl (fun a x => x.2.foldl (fun h i => h*10+i+1) (a*10+5)) 0
def row (m n b : Nat) : List Nat :=
  let q := small b
  let xs := (List.range m).map fun i => n / 8^(m-1-i) % 8
  let a := log q false 0 xs
  let z := log q true 0 xs
  if run q 0 xs != baseline q xs || a.length != z.length then []
  else [m,n,b,if run q 0 xs then 1 else 0,z.length,encode a,encode z,
    (hits a).length,(hits z).length,invoice rate a,invoice rate z+1+z.length]
#eval show IO Unit from do
  for m in List.range 4 do
    for n in List.range (8^m) do
      for b in List.range 16 do
        IO.println (String.intercalate "," ((row m n b).map toString))
""".encode()


def main():
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("python3 -IB compare.py BUILD")
    build = Path(sys.argv[1]).resolve()
    here = Path(__file__).resolve().parent
    lean = os.getenv("LEAN_BIN", "lean")
    env = dict(os.environ, LEAN_PATH=str(build))
    assert b"version 4.30.0," in subprocess.check_output([lean, "--version"], cwd=build, env=env)
    expected = subprocess.check_output([sys.executable, "-IB", str(here / "check_scan.py")])
    actual = subprocess.run([lean, "-j2", "--stdin"], input=QUERY, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, cwd=build, env=env)
    assert actual.returncode == 0, actual.stdout[:1024]
    groups = [[0] * 8 for _ in range(2)]
    for i, (a, b) in enumerate(zip(expected.splitlines(), actual.stdout.splitlines(), strict=True)):
        assert a == b, (i, a, b)
        _, _, _, ok, _, _, _, before, after, old, new = map(int, a.split(b","))
        values = [1, before, after, old, new, int(new < old), int(new > old), int(new == old)]
        groups[ok] = [x + y for x, y in zip(groups[ok], values, strict=True)]
    assert len(expected.splitlines()) == 9360 and expected == actual.stdout
    print("Lean 4.30.0 and Python, rows 9360, fields 11")
    print("query", sha256(QUERY).hexdigest())
    print("csv", len(expected), sha256(expected).hexdigest())
    for name, totals in zip(["reject", "pass"], groups, strict=True):
        print(name, *totals)


if __name__ == "__main__":
    main()
