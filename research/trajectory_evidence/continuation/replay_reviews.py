"""Replay the anonymous counterexamples against an already built Lean tree."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
if not __debug__ or len(sys.argv) != 2:
    raise SystemExit("Run python3 -IB replay_reviews.py BUILD")
build = Path(sys.argv[1]).resolve()
assert (build / "ReviewFields.olean").is_file()
env = dict(os.environ, LEAN_PATH=str(build))
lean = os.getenv("LEAN_BIN", "lean")
assert b"version 4.30.0," in subprocess.check_output([lean, "--version"], cwd=build, env=env)
for line in (HERE / "review-check.txt").read_text().splitlines():
    name, which, digest, rc, size = line.split()
    assert Path(name).name == name and rc == size == "0"
    blocks = re.findall(rb"^```lean\n(.*?)^```", (HERE/name).read_bytes(), re.M | re.S)
    block = blocks[int(which)-1]
    assert digest == hashlib.sha256(block).hexdigest()
    result = subprocess.run([lean, "-j2", "--stdin"], input=block, cwd=build,
                            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert not result.returncode and not result.stdout, (name, result.stdout)
    print(name, len(re.findall(rb'^example', block, re.M)), digest)
snippet, = re.findall(rb"^~~~lean\n(.*?)^~~~", (HERE / "ReadSupport.md").read_bytes(), re.M | re.S)
data = subprocess.check_output([lean, "-j2", "--stdin"], cwd=build, env=env,
                               input=snippet, stderr=subprocess.STDOUT)
assert data == (HERE / "dependency-example.txt").read_bytes()
print("Dependency challenge result matches")
