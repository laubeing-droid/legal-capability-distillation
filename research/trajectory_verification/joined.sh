#!/usr/bin/env bash
# Append the reviewed handoff only after both frozen A builds pass.
set -euo pipefail
umask 077
unset LEAN_PATH PYTHONPATH PYTHONOPTIMIZE
cd "$(dirname "$0")"
src=$PWD
export PATH="$(dirname "$LEAN_BIN"):$PATH"
"$LEAN_BIN" --version | grep -F 'version 4.30.0,'
out=$(realpath "$1")
cmp "$out/Amended.out" ../trajectory_controlled/rectified/local-axioms.txt
mods=(Transport20 TeacherSufficiency20 AttentionDAG20 TransformerStackDAG20 GeneralizationCost20 Closure20)
cd g20
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = 6
sha256sum -c SHA256SUMS
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|opaque|extern|implemented_by|run_tac|elab|macro|run_cmd|initialize|syntax|builtin_initialize|partial)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
cd "$out"
export LEAN_PATH="$PWD"
for m in "${mods[@]}" Joined; do
  test ! -e "$m.olean" && test ! -e "$m.lean" || exit 1
done
for m in "${mods[@]}"; do
  cp "$src/g20/$m.lean" .
  echo "Checking $m"
  "$LEAN_BIN" -j2 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.out"
  test ! -s "$m.out"
done
{
  grep '^import ' Amended.lean
  for m in "${mods[@]}"; do echo "import $m"; done
  grep '^#print axioms ' Amended.lean
  for m in "${mods[@]}"; do
    awk -v m="$m" '/^theorem / {print "#print axioms " m "." $2}' "$m.lean"
  done
} > Joined.lean
"$LEAN_BIN" -j2 -o Joined.olean Joined.lean > Joined.out 2>&1 || { cat Joined.out; exit 1; }
python3 -IB - <<'PY'
import hashlib, re
from pathlib import Path
old=Path("Amended.out").read_bytes()
raw=Path("Joined.out").read_bytes()
assert raw.startswith(old)
assert hashlib.sha256(old).hexdigest()=="55f7fc8fe4fc31ff79ed9638060fae5922fba5f66c1f93fec843c6b6a11850c1"
expected=re.findall(r'^#print axioms (\S+)$',Path("Joined.lean").read_text(),re.M)
names=[]
for row in re.sub(r',\n\s+', ', ',raw.decode()).splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", row)
    assert m,row
    names.append(m[1])
    if m[2]:
        assert set(m[2].split(", ")) <= {"propext","Quot.sound","Classical.choice"},row
assert names==expected and len(names)==len(set(names))==1312
assert names[1210]=="ClosureA.compared"
assert "Closure20.openTransformerWhiteBoxToControlledEndToEnd20" in names
assert "Closure20.draftWitnessRejected20" in names
assert "Closure20.compiledMiniTransformerWhiteBoxClosureWitness20" not in names
print(raw[len(old):].decode(),end="")
print("A_G_AUDIT",len(names),len(names)-1211,hashlib.sha256(raw).hexdigest())
PY
echo 'd86d9d8fe94549275f39199f17f8e99b2b295003bfc48b2f3ca43cedf2e92997  Joined.out' | sha256sum -c
leanchecker --fresh -v Joined
echo 'A_G_FRESH_OK'
