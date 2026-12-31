"""Replay the finite receipt audit in independent Python and in Lean."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

QUERY = """import EchoFold
open ActionBank BatchCases
def letter (s : Nat) : Nat → Event
  | 0 => fire j s 2 0 4
  | 1 => reply j s 0 0
  | 2 => reply k s 0 0
  | 3 => {revoke with serial := s}
  | 4 => reply k s 1 5
  | 5 => {echo with serial := s, valid := false}
  | 6 => reply k s 0 5
  | _ => ⟨s,8,k,1,.clear 5,true,1⟩
#eval show IO Unit from do
  for p in [0,1,4,6,7,8] do
    let pre := events.take p
    for m in List.range 4 do
      for n in List.range (8^m) do
        let ys := (List.range m).map fun i => letter (p+i) (n / 8^(m-1-i) % 8)
        let xs := pre ++ ys
        let old := ReceiptGate.inspect [] xs
        let single := BookClosure.roster [k] xs
        if old != ReceiptGate.inspect pre ys ||
           (single && old != EchoFold.inspect k xs) ||
           EchoFold.check k packet xs != BookClosure.check [k] packet xs then
          throw (IO.userError "receipt mismatch")
        IO.println (String.intercalate ","
          ([p,m,n,if old then 1 else 0,if single then 1 else 0].map toString))
""".encode()


def main():
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("python3 -IB compare.py BUILD")
    build = Path(sys.argv[1]).resolve()
    lean = os.getenv("LEAN_BIN", "lean")
    env = dict(os.environ, LEAN_PATH=str(build))
    assert b"version 4.30.0," in subprocess.check_output([lean, "--version"], cwd=build, env=env)
    oracle = Path(__file__).resolve().with_name("check_echo.py")
    expected = subprocess.check_output([sys.executable, "-IB", str(oracle)])
    actual = subprocess.run([lean, "-j2", "--stdin"], input=QUERY, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, cwd=build, env=env)
    assert not actual.returncode, actual.stdout[:1024]
    passes = {p: 0 for p in (0, 1, 4, 6, 7, 8)}
    counts = [[0, 0], [0, 0]]
    for a, b in zip(expected.splitlines(keepends=True), actual.stdout.splitlines(keepends=True),
                    strict=True):
        base, flag = b.rsplit(b",", 1)
        assert base + b"\n" == a, (a, b)
        p, m, n, ok = map(int, base.split(b","))
        single = int(flag)
        assert single == all(n // 8**i % 8 >= 2 for i in range(m))
        counts[single][ok] += 1
        passes[p] += ok
    assert sum(map(sum, counts)) == 3510
    print("Lean 4.30.0 and Python, rows 3510, fields 4")
    print("query", sha256(QUERY).hexdigest())
    print("csv", len(expected), sha256(expected).hexdigest())
    print("prefix", *passes)
    print("inspect_pass", *passes.values())
    print("scope reject pass")
    print("all keys k", *counts[1])
    print("key j present", *counts[0])


if __name__ == "__main__":
    main()
