#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
echo '1d2cc5f1f04045ca32da299e43584fc134135591da58980f174578b5f8533d2c  ../transfer_contract/check.sh' | sha256sum -c
modules=(Compare18 Cell18 Graph18 Cover18 Heads18 Choice18 Meter18 Synth18 Slice18 Extract18 Routes18 Rescue18 Zero18 Pack18 Prune18 Protected18 Delivery18 Closure18)
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = "${#modules[@]}"
base=$(mktemp -d)
cp -R ../controlled ../capacity ../transfer_math ../transfer_refinement ../transfer_compact ../transfer_sparse ../transfer_contract "$base/"
cp ./*.lean "$base/transfer_contract/"
sed -e "s/Recheck17 Closure17)/Recheck17 Closure17 ${modules[*]})/" \
    -e 's/Contract audit/Equivalent audit/' \
    ../transfer_contract/check.sh > "$base/transfer_contract/check.sh"
grep -F "Closure17 ${modules[*]})" "$base/transfer_contract/check.sh"
bash "$base/transfer_contract/check.sh"
