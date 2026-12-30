#!/usr/bin/env bash
# Extend the previous compiler driver in a disposable tree, preserving its sources.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
echo '171dd580e93183255da4a3477e25d446512d370f558214a6afcd1854c92f3119  ../controlled/check_lean.sh' | sha256sum -c
sandbox=$(mktemp -d)
mkdir "$sandbox/controlled" "$sandbox/capacity"
cp ../controlled/*.lean ./*.lean "$sandbox/controlled/"
cp ../capacity/Capacity.lean "$sandbox/capacity/"
modules=(Inverse Rate Dynamics Program SystemProof Compiler Flow Gain EndToEnd Interfaces Evolution Interpreter Finite Teacher Assets Total Meter Release)
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = "${#modules[@]}"
for mod in "${modules[@]}"; do
  test -f "$mod.lean"
  grep -q "^namespace $mod$" "$mod.lean"
  grep -q '^theorem ' "$mod.lean"
done
sed -e "s/^modules=(\\(.*\\))$/modules=(\\1 ${modules[*]})/" \
    -e 's/Lean axiom audit/General transfer audit/' \
    -e "s/split -l 16/split -l 22/" \
    -e 's/head -c 48000/head -c 4000/' \
    ../controlled/check_lean.sh > "$sandbox/controlled/check_lean.sh"
grep -F "Closure ${modules[*]})" "$sandbox/controlled/check_lean.sh"
bash "$sandbox/controlled/check_lean.sh"
