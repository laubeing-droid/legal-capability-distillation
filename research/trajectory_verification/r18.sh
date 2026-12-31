#!/usr/bin/env bash
# Append only after A, G, Review34, Review78 and Review917 have passed in this same output directory.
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
echo '1c2209a15ff4eef28f196f2cf1874d25d6439fd06b9b41480cf2b6d96141e115  r917.sh' | sha256sum -c
echo 'e61d595dab9362feffd63d3108a29700d0acd02d212b8d1919c440c59f43a712  r917/SHA256SUMS' | sha256sum -c
mods=(Identity18 Witness18 Port18 Triangle18 Increment18 Pragmatic18 Admission18 Shared18 Fixed18 Settlement18)
cd r18
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = 10
sha256sum -c SHA256SUMS
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|opaque|extern|implemented_by|run_tac|elab|macro|run_cmd|initialize|syntax|builtin_initialize|partial)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
cd "$out"
export LEAN_PATH="$PWD"
for m in "${mods[@]}" ReviewR18; do
  test ! -e "$m.olean" && test ! -e "$m.lean" || exit 1
done
for m in "${mods[@]}"; do
  cp "$src/r18/$m.lean" .
  echo "Checking $m"
  "$LEAN_BIN" -j2 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.out"
  test ! -s "$m.out"
done
{
  echo 'import Review917'
  for m in "${mods[@]}"; do echo "import $m"; done
  grep '^#print axioms ' Review917.lean
  for m in "${mods[@]}"; do
    awk -v m="$m" '/^theorem / {print "#print axioms " m "." $2}' "$m.lean"
  done
} > ReviewR18.lean
"$LEAN_BIN" -j2 -o ReviewR18.olean ReviewR18.lean > ReviewR18.out 2>&1 || { cat ReviewR18.out; exit 1; }
python3 -IB - <<'PY'
import hashlib, re
from pathlib import Path
old=Path("Review917.out").read_bytes()
raw=Path("ReviewR18.out").read_bytes()
assert raw.startswith(old)
assert hashlib.sha256(old).hexdigest()=="0f64aa5c80b35daaf19a1897a4e52b837ac7cd01038274eea551377e95d4639a"
expected=re.findall(r'^#print axioms (\S+)$',Path("ReviewR18.lean").read_text(),re.M)
names=[]
for row in re.sub(r',\n\s+', ', ',raw.decode()).splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", row)
    assert m,row
    names.append(m[1])
    if m[2]:
        assert set(m[2].split(", ")) <= {"propext","Quot.sound","Classical.choice"},row
assert names==expected and len(names)==len(set(names))==1776
assert names[1311]=="Closure20.draftMarginFails20"
assert names[1312]=="Inverse34.inverse" and names[1382]=="Boundary34.absent"
assert names[1383]=="Domain78.domainError" and names[1476]=="Joint78.arithmetic"
assert names[1477]=="Route9.selected" and names[1676]=="Scope17.gaps"
assert names[1677]=="Identity18.exactSupport" and names[-1]=="Settlement18.dispatchGuard"
assert names[1210]=="ClosureA.compared"
assert "Closure20.openTransformerWhiteBoxToControlledEndToEnd20" in names
assert "Closure20.draftWitnessRejected20" in names
assert "Closure20.compiledMiniTransformerWhiteBoxClosureWitness20" not in names
print(raw[len(old):].decode(),end="")
print("A_R18_AUDIT",len(names),len(names)-1677,hashlib.sha256(raw).hexdigest())
PY
echo '8a20b6e8bd35af7ff820f70e7ce258b84cb2fdc1d1da0588641aae91a5a1c474  ReviewR18.out' | sha256sum -c
leanchecker --fresh -v ReviewR18
echo 'A_R18_FRESH_OK'
