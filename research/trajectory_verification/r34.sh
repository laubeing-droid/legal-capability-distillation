#!/usr/bin/env bash
# Run after the frozen A and G replays, from the same fresh output directory.
set -euo pipefail
umask 077
unset LEAN_PATH PYTHONPATH PYTHONOPTIMIZE
cd "$(dirname "$0")"
src=$PWD
export PATH="$(dirname "$LEAN_BIN"):$PATH"
"$LEAN_BIN" --version | grep -F 'version 4.30.0,'
out=$(realpath "$1")
echo '0d8656cacd1761ccfe23cfe5dd6d45cc392ba9a2836e61826f814156300e2053  frozen-a.sh' | sha256sum -c
echo '703b23be12401a69e3101caf1f5103c9b99583225a983d07479c0dd60b8cb282  joined.sh' | sha256sum -c
echo '99dae32a68566ba4c360c34f7c808972ac38fd83ec64969e9471f318ec1c118a  g20/SHA256SUMS' | sha256sum -c
mods=(Inverse34 Probe34 Envelope34 Schedule34 Identify34 Scale34 Forms34 Boundary34)
cd r34
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = 8
sha256sum -c SHA256SUMS
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|opaque|extern|implemented_by|run_tac|elab|macro|run_cmd|initialize|syntax|builtin_initialize|partial)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
cd "$out"
export LEAN_PATH="$PWD"
for m in "${mods[@]}" Review34; do
  test ! -e "$m.olean" && test ! -e "$m.lean" || exit 1
done
for m in "${mods[@]}"; do
  cp "$src/r34/$m.lean" .
  echo "Checking $m"
  "$LEAN_BIN" -j2 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.out"
  test ! -s "$m.out"
done
{
  echo 'import Joined'
  for m in "${mods[@]}"; do echo "import $m"; done
  grep '^#print axioms ' Joined.lean
  for m in "${mods[@]}"; do
    awk -v m="$m" '/^theorem / {print "#print axioms " m "." $2}' "$m.lean"
  done
} > Review34.lean
"$LEAN_BIN" -j2 -o Review34.olean Review34.lean > Review34.out 2>&1 || { cat Review34.out; exit 1; }
python3 -IB - <<'PY'
import hashlib, re
from pathlib import Path
old=Path("Joined.out").read_bytes()
raw=Path("Review34.out").read_bytes()
assert raw.startswith(old)
assert hashlib.sha256(old).hexdigest()=="d86d9d8fe94549275f39199f17f8e99b2b295003bfc48b2f3ca43cedf2e92997"
expected=re.findall(r'^#print axioms (\S+)$',Path("Review34.lean").read_text(),re.M)
names=[]
for row in re.sub(r',\n\s+', ', ',raw.decode()).splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", row)
    assert m,row
    names.append(m[1])
    if m[2]:
        assert set(m[2].split(", ")) <= {"propext","Quot.sound","Classical.choice"},row
assert names==expected and len(names)==len(set(names))==1383
assert names[1311]=="Closure20.draftMarginFails20"
assert names[1312]=="Inverse34.inverse" and names[-1]=="Boundary34.absent"
assert names[1210]=="ClosureA.compared"
assert "Closure20.openTransformerWhiteBoxToControlledEndToEnd20" in names
assert "Closure20.draftWitnessRejected20" in names
assert "Closure20.compiledMiniTransformerWhiteBoxClosureWitness20" not in names
print(raw[len(old):].decode(),end="")
print("A_R34_AUDIT",len(names),len(names)-1312,hashlib.sha256(raw).hexdigest())
PY
echo '73d25693800fa10796c924017d267f269dc37094ff2c3cba69104df06c287045  Review34.out' | sha256sum -c
leanchecker --fresh -v Review34
echo 'A_R34_FRESH_OK'
