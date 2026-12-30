#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
echo '73ade266b49f2f2b07c9d958f4a19718f2209b767efbc64d0b1e5cc1f3e1b7e9  ../transfer_refinement/check.sh' | sha256sum -c
modules=(Binary Gate Origin Interval Surface Batch Shared Engine Clocked Veto Bind Tariff Bridge Shadow Requests Dispatch Walk Couple Cursor Closure15)
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = "${#modules[@]}"
base=$(mktemp -d)
cp -R ../controlled ../capacity ../transfer_math ../transfer_refinement "$base/"
cp ./*.lean "$base/transfer_refinement/"
sed -e "s/Unroll Seal Bounded)/Unroll Seal Bounded ${modules[*]})/" \
    -e 's/Refinement audit/Compact audit/' -e 's/split -l 30/split -l 41/' \
    ../transfer_refinement/check.sh > "$base/transfer_refinement/check.sh"
grep -F "Bounded ${modules[*]})" "$base/transfer_refinement/check.sh"
bash "$base/transfer_refinement/check.sh"
