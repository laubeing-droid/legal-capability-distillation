#!/usr/bin/env bash
# Audit argumentslot against the exact ReviewLanguage prefix.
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
echo '6159d6b5afc63dfc29827a047bd45537287266c7915d56b46a9d02ebeef3e076  r18.sh' | sha256sum -c
echo 'a4ef022cc93b36e4bf57e90212050c452586b15b2fbc9f971eb8f653743ac1a8  r18/SHA256SUMS' | sha256sum -c
echo 'fd3439abca8d4171aef2a18a3190b57e785f82eb928aa1bb7c144188fdf5b273  r1921.sh' | sha256sum -c
echo 'b70b64025a5ede86dae784006b123cb0f93c3c2a3b8eac270cc5c68e25baf901  r1921/SHA256SUMS' | sha256sum -c
echo '620fe4ec24885e3b4decaa2c722fa15f6620da4966dbfe787f8bbc481c13be78  continuation.sh' | sha256sum -c
echo 'a482e8f61d27e1e58244c0eacc0b9c959074a2a772fc4a799434f1e1445de999  continuation/SHA256SUMS' | sha256sum -c
echo '01c0d31fcce22cd79c0f09957d4f96263258cce7cdf929891202d40c7914fe65  fields.sh' | sha256sum -c
echo '92cbed2758d6b8d9fc0bb4825e995d70fd7c39212c1add224669c9b1a9232e0a  fields/SHA256SUMS' | sha256sum -c
echo '0e61193f8732d58d65126c7f2168b514c0f713cbc86b7d288fa4cfde412027b8  scope.sh' | sha256sum -c
echo 'bc2b43c6b78a145a28fd48f86e69afd776156d0c58d1f19067a7b66f1485ceef  scope/SHA256SUMS' | sha256sum -c
echo '9bdef2d323d7b0524e362db64e3d49583320109ef40892dc56f806cbdf6d55e6  chronicle.sh' | sha256sum -c
echo 'c6fd99d393204de883191c2cb9fcbcedc18b8701aac680c548158a1064149cff  chronicle/SHA256SUMS' | sha256sum -c
echo 'd62b9d9f055997f200dd4d23efeee0b7c27c1ce4f626976f0a68e90f6cc04288  sharedrun.sh' | sha256sum -c
echo '2900c4eecb3a1f3b33088c169727a33dfd8e9716ddd9400f6817ada74428ba49  sharedrun/SHA256SUMS' | sha256sum -c
echo '0da33062bc438cb057e6b603e1a89418a2155687a1e3454b80e68cc35375a364  frontier.sh' | sha256sum -c
echo '067bc7e81e64df8267e9fc0fe615425e97d8e1a3a6b69b434c6ff7902c615143  frontier/SHA256SUMS' | sha256sum -c
echo 'b498403cb63fe1141a51b3d22e6505c55a5184310ff583f38d755b986b83fa31  slotindex.sh' | sha256sum -c
echo 'c3d218dcadf2842c69198d6d7993ff6c26f3dbaa2c6324d39e087ccaafd7cc20  slotindex/SHA256SUMS' | sha256sum -c
echo 'b6ea41f4e547d8616d6b76d30aa6f82d0cd8baa0b8eaeec2680f6ed87c826c8c  relay.sh' | sha256sum -c
echo '6fa48b270456e9571499398e4bcdcfaf69c33b456574f03f58acd24599af5fa9  relay/SHA256SUMS' | sha256sum -c
echo '7245f63b252d89918884d124aca3262e9ecfd9844f02963252d1f796dae5e5ce  p8core.sh' | sha256sum -c
echo 'e6b3cf1c8b01d5fc65d08a9d9733268325e991eb8f95a03ca847a05edb9504bd  p8core/SHA256SUMS' | sha256sum -c
echo 'fa5c38fdff5030d89a0237abd44038a9ff9ef418b79d8ea0860403ab6004e822  p8state.sh' | sha256sum -c
echo 'f61991f9ce9703d977a8b255a05d1cd52bf196d321cf17867485f1b6217b3791  p8state/SHA256SUMS' | sha256sum -c
echo '75c12dcd47f85bd1516b5bd42395069a474d5023d2532a5ed8a3662c38b7befa  p8rules.sh' | sha256sum -c
echo 'dd1e456fbd53095569d91e2f64802cb5073467dfa027b662c7df1daea219c731  p8rules/SHA256SUMS' | sha256sum -c
echo '5da91e3cf7048129355cc73703684ba6c9e2d0fb2d5da7e804503b7ade18a5a4  langattn.sh' | sha256sum -c
echo '63d1ff8909e0f2ad8d456eca12b5f7afdea9f2e212bbff60ab1398aa030b8db7  langattn/SHA256SUMS' | sha256sum -c
echo '5c3b3ee316adf26bd9d0c017e949d851027ca1cc885748e2c63d56cd3ef94177  language.sh' | sha256sum -c
echo '583eb97db0c82ec1fc4f3a449322fad6864f33572799f8da40d3601e6fce2aa4  language/SHA256SUMS' | sha256sum -c
mods=(SlotTransfer)
cd argumentslot
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = 1
sha256sum -c SHA256SUMS
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|opaque|extern|implemented_by|run_tac|elab|macro|run_cmd|initialize|syntax|builtin_initialize|partial)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
cd "$out"
export LEAN_PATH="$PWD"
for m in "${mods[@]}" ReviewArgumentSlot; do
  test ! -e "$m.olean" && test ! -e "$m.lean" || exit 1
done
for m in "${mods[@]}"; do
  cp "$src/argumentslot/$m.lean" .
  echo "Checking $m"
  "$LEAN_BIN" -j2 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.out"
  test ! -s "$m.out"
done
{
  echo 'import ReviewLanguage'
  for m in "${mods[@]}"; do echo "import $m"; done
  grep '^#print axioms ' ReviewLanguage.lean
  for m in "${mods[@]}"; do
    awk -v m="$m" '/^theorem / {print "#print axioms " m "." $2}' "$m.lean"
  done
} > ReviewArgumentSlot.lean
"$LEAN_BIN" -j2 -o ReviewArgumentSlot.olean ReviewArgumentSlot.lean > ReviewArgumentSlot.out 2>&1 || { cat ReviewArgumentSlot.out; exit 1; }
python3 -IB - <<'PY'
import hashlib, re
from pathlib import Path
old=Path("ReviewLanguage.out").read_bytes()
raw=Path("ReviewArgumentSlot.out").read_bytes()
assert raw.startswith(old)
assert hashlib.sha256(old).hexdigest()=="39a54f5a4df2401ed2e53dc91e938614dc6bec4521994de1fe47acd0e05f42fb"
expected=re.findall(r'^#print axioms (\S+)$',Path("ReviewArgumentSlot.lean").read_text(),re.M)
names=[]
for row in re.sub(r',\n\s+', ', ',raw.decode()).splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", row)
    assert m,row
    names.append(m[1])
    if m[2]:
        assert set(m[2].split(", ")) <= {"propext","Quot.sound","Classical.choice"},row
assert names==expected and len(names)==len(set(names))==2586
assert names[1311]=="Closure20.draftMarginFails20"
assert names[1312]=="Inverse34.inverse" and names[1382]=="Boundary34.absent"
assert names[1383]=="Domain78.domainError" and names[1476]=="Joint78.arithmetic"
assert names[1477]=="Route9.selected" and names[1676]=="Scope17.gaps"
assert names[1677]=="Identity18.exactSupport" and names[1775]=="Settlement18.dispatchGuard"
assert names[1776]=="Watch19.projection" and names[1898]=="Choice20.localLoss"
assert names[1899]=="SeriesWatch.sheetBound" and names[1999]=="PolicyDiary.certified"
assert names[2000]=="FieldGate.exactFrame" and names[2006]=="FieldGate.extraWrite"
assert names[2007]=="ClockCells.crossed" and names[2094]=="SeedGuard.undecided"
assert names[2095]=="CurrentRead.passed" and names[2186]=="TrialCases.capacity"
assert names[2187]=="WorkUnion.billAppend" and names[2292]=="BatchCases.combined"
assert names[2293]=="CutScan.span" and names[2333]=="FrontRates.strictFamily"
assert names[2334]=="SlotTable.start" and names[2391]=="SlotJoint.witness"
assert names[2392]=="EchoFold.advance" and names[2433]=="RelayTrial.contrast"
assert names[2434]=="Mat8Calc.absPlus" and names[2486]=="Budget8.overlap"
assert names[2487]=="P8Messages.transport" and names[2518]=="P8Timing.staleKey"
assert names[2519]=="ChainPages.exactScan" and names[2550]=="ToolChoice.progress"
assert names[2551]=="GateSlice.removed" and names[2570]=="AttnBound.drift"
assert names[2571]=="LayerTransfer.above" and names[2581]=="PrefixChoice.tieUnsafe"
assert names[2582]=="SlotTransfer.exactOrder" and names[-1]=="SlotTransfer.transfer"
assert names[1210]=="ClosureA.compared"
assert "Closure20.openTransformerWhiteBoxToControlledEndToEnd20" in names
assert "Closure20.draftWitnessRejected20" in names
assert "Closure20.compiledMiniTransformerWhiteBoxClosureWitness20" not in names
print(raw[len(old):].decode(),end="")
print("A_ARGUMENTSLOT_AUDIT",len(names),len(names)-2582,hashlib.sha256(raw).hexdigest())
PY
echo '7120485c08bb84781099b6a3482a691783b0793c02c69b6bb9ca67d34c82f74d  ReviewArgumentSlot.out' | sha256sum -c
leanchecker --fresh -v ReviewArgumentSlot
echo 'A_ARGUMENTSLOT_FRESH_OK'
