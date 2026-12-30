#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
echo 'fd0f6381c7d680c1434676553cc2adec6c3998e92c42d3dfacaf49bf36367b1d  ../transfer_compact/check.sh' | sha256sum -c
modules=(Window Blind Posterior Price Validate Tickets Panel Prune Capacity16 Pairwise Align Cut Scope Invoice Attach Replay Saving Balance Closure16)
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = "${#modules[@]}"
base=$(mktemp -d)
cp -R ../controlled ../capacity ../transfer_math ../transfer_refinement ../transfer_compact "$base/"
cp ./*.lean "$base/transfer_compact/"
sed -e "s/Cursor Closure15)/Cursor Closure15 ${modules[*]})/" \
    -e 's/Compact audit/Sparse audit/' -e 's/split -l 41/split -l 50/' \
    ../transfer_compact/check.sh > "$base/transfer_compact/check.sh"
grep -F "Closure15 ${modules[*]})" "$base/transfer_compact/check.sh"
bash "$base/transfer_compact/check.sh"
