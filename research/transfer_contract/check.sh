#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
echo '303c9f85a3abe3cbea4614f833ac4ced8cebe3dca5351fa200a252cc642fb859  ../transfer_sparse/check.sh' | sha256sum -c
modules=(Fitting Journeys Kernel17 Meaning Repair Bandwidth Regression Guard17 Schema17 Agreement Costs17 Swap17 Issue17 Signed Charge17 Recheck17 Closure17)
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = "${#modules[@]}"
base=$(mktemp -d)
cp -R ../controlled ../capacity ../transfer_math ../transfer_refinement ../transfer_compact ../transfer_sparse "$base/"
cp ./*.lean "$base/transfer_sparse/"
sed -e "s/Balance Closure16)/Balance Closure16 ${modules[*]})/" \
    -e 's/Sparse audit/Contract audit/' -e 's/split -l 50/split -C 3999/' \
    ../transfer_sparse/check.sh > "$base/transfer_sparse/check.sh"
grep -F "Closure16 ${modules[*]})" "$base/transfer_sparse/check.sh"
bash "$base/transfer_sparse/check.sh"
