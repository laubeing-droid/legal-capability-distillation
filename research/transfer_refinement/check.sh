#!/usr/bin/env bash
# Extend the frozen driver in scratch space. Recheck every earlier declaration.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
sha256sum -c <(echo 'ff5c69909e877cef0b6467f3ab89f9ab6fced25403ad0575e7e9905082be3cfd  ../transfer_math/check.sh')
modules=(Recover Delta Wiring Lattice Fast Cover Mixed Frozen Trials Kernel Stair Heads Unroll Seal Bounded)
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = "${#modules[@]}"
base=$(mktemp -d)
mkdir "$base/transfer_math"
cp -R ../controlled ../capacity "$base/"
cp ../transfer_math/*.lean ./*.lean "$base/transfer_math/"
sed -e "s/Total Meter Release)/Total Meter Release ${modules[*]})/" \
    -e 's/General transfer audit/Refinement audit/' \
    -e 's/split -l 22/split -l 30/' \
    ../transfer_math/check.sh > "$base/transfer_math/check.sh"
grep -F "Release ${modules[*]})" "$base/transfer_math/check.sh"
bash "$base/transfer_math/check.sh"
