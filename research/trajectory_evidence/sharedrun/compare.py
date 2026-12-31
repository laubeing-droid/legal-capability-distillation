"""Independently reduce the same five events using the checked Lean definitions."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys

QUERY = """import DispatchBook
open ActionBank DispatchBook
def A : Protocol11.Key := ⟨1,1,1,0,5⟩
def B : Protocol11.Key := ⟨1,2,1,0,6⟩
def event (i d : Nat) : Event :=
  let key := if d = 2 then B else A
  let gen := if d = 5 ∨ d = 6 then 1 else 0
  let op := match d with
  | 3 => Op.clear 0
  | 4 => Op.confirm 0
  | 6 => Op.confirm 3
  | 7 => Op.restart
  | _ => Op.offer key 8 5
  ⟨i,d,key,gen,op,true,1⟩
def number : Mark → Nat
  | .skip => 0
  | .send => 1
  | .failed => 2
  | .success => 3
def value (n : Nat) : List Nat :=
  let xs := (List.range 5).map fun i => event i ((n / 8^(4-i)) % 8)
  let z := xs.foldl (fun r e =>
    (next A r.1 e, 4 * r.2 + number (decideStep A r.1 e))) (({} : Slot),0)
  [n,(picks A .send {} xs).length,(picks A .failed {} xs).length,
    (picks A .success {} xs).length,opened (stop A {} xs),(stop A {} xs).gen,
    (picks B .send {} xs).length,opened (stop B {} xs),
    WorkUnion.bill amount (sends [A,B] xs),z.2]
#eval show IO Unit from do
  for i in List.range (8^5) do
    IO.println (String.intercalate "," ((value i).map toString))
""".encode()


def main():
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("python3 -IB compare.py BUILD")
    build = Path(sys.argv[1]).resolve()
    path = Path(__file__).resolve().parent
    ref = subprocess.check_output([sys.executable, "-IB", str(path/"check_slots.py")])
    lean = os.getenv("LEAN_BIN", "lean")
    env = dict(os.environ, LEAN_PATH=str(build))
    assert b"version 4.30.0," in subprocess.check_output([lean, "--version"], env=env, cwd=build)
    r = subprocess.run([lean, "-j2", "--stdin"], input=QUERY, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, cwd=build, env=env)
    assert r.returncode == 0, r.stdout[:800]
    for i, (x, y) in enumerate(zip(ref.splitlines(), r.stdout.splitlines(), strict=True)):
        assert x == y and len(x.split(b",")) == 10, (i, x, y)
    assert len(ref.splitlines()) == 8**5 and ref == r.stdout
    print("lean 4.30.0, python, 32768 rows, 10 fields")
    print("query", hashlib.sha256(QUERY).hexdigest())
    print("csv", len(ref), hashlib.sha256(ref).hexdigest())


if __name__ == "__main__":
    main()
