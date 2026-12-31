#!/usr/bin/env bash
# Append only after A, G, Review34 and Review78 have passed in this same output directory.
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
echo '36057d093b80e0bee2b1bca3ff4f5abc4dec4548535f289340e611a35594ddc3  r34.sh' | sha256sum -c
echo '77fa577a2c503a1a295ad36614c12a6347af9fd02b772ba2d5600b96ea03843d  r34/SHA256SUMS' | sha256sum -c
echo '1a8169ff7565f8eb1d3672083a5f2329a80f6d1a842ec0219b78171399d6a969  r78.sh' | sha256sum -c
echo '87f83d9c8753d27fcf3e60699842cab7a1fe6fb73b3a1c6836051ac7063ead87  r78/SHA256SUMS' | sha256sum -c
mods=(Route9 Horn9 Transfer10 Protocol11 Balance12 Tail13 Trace13 Calendar14 Inquiry15 Privacy16 Group17 Frontier17 Scope17)
cd r917
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = 13
sha256sum -c SHA256SUMS
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|opaque|extern|implemented_by|run_tac|elab|macro|run_cmd|initialize|syntax|builtin_initialize|partial)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
cd "$out"
export LEAN_PATH="$PWD"
for m in "${mods[@]}" Review917; do
  test ! -e "$m.olean" && test ! -e "$m.lean" || exit 1
done
for m in "${mods[@]}"; do
  cp "$src/r917/$m.lean" .
  echo "Checking $m"
  "$LEAN_BIN" -j2 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.out"
  test ! -s "$m.out"
done
{
  echo 'import Review78'
  for m in "${mods[@]}"; do echo "import $m"; done
  grep '^#print axioms ' Review78.lean
  for m in "${mods[@]}"; do
    awk -v m="$m" '/^theorem / {print "#print axioms " m "." $2}' "$m.lean"
  done
} > Review917.lean
"$LEAN_BIN" -j2 -o Review917.olean Review917.lean > Review917.out 2>&1 || { cat Review917.out; exit 1; }
python3 -IB - <<'PY'
import hashlib, re
from pathlib import Path
old=Path("Review78.out").read_bytes()
raw=Path("Review917.out").read_bytes()
assert raw.startswith(old)
assert hashlib.sha256(old).hexdigest()=="441afa53c2dd0d3254eeefc860bc648a9d9ec345432638fa8dd62ca4d3c9a359"
expected=re.findall(r'^#print axioms (\S+)$',Path("Review917.lean").read_text(),re.M)
names=[]
for row in re.sub(r',\n\s+', ', ',raw.decode()).splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", row)
    assert m,row
    names.append(m[1])
    if m[2]:
        assert set(m[2].split(", ")) <= {"propext","Quot.sound","Classical.choice"},row
assert names==expected and len(names)==len(set(names))==1677
assert names[1311]=="Closure20.draftMarginFails20"
assert names[1312]=="Inverse34.inverse" and names[1382]=="Boundary34.absent"
assert names[1383]=="Domain78.domainError" and names[1476]=="Joint78.arithmetic"
assert names[1477]=="Route9.selected" and names[-1]=="Scope17.gaps"
assert names[1210]=="ClosureA.compared"
assert "Closure20.openTransformerWhiteBoxToControlledEndToEnd20" in names
assert "Closure20.draftWitnessRejected20" in names
assert "Closure20.compiledMiniTransformerWhiteBoxClosureWitness20" not in names
print(raw[len(old):].decode(),end="")
print("A_R917_AUDIT",len(names),len(names)-1477,hashlib.sha256(raw).hexdigest())
PY
echo '0f64aa5c80b35daaf19a1897a4e52b837ac7cd01038274eea551377e95d4639a  Review917.out' | sha256sum -c
leanchecker --fresh -v Review917
echo 'A_R917_FRESH_OK'
