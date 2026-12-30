#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
echo 'cab5936fb45a89747817bbdb47aba61e3d542b7d09fd670fcad05f924cdfb291  ../transfer_equivalence/check.sh' | sha256sum -c
modules=(Spine19 GroupA19 GroupB19 GroupC19 GroupD19 GroupE19 GroupF19 Closure19)
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = "${#modules[@]}"
base=$(mktemp -d)
cp -R ../controlled ../capacity ../transfer_math ../transfer_refinement ../transfer_compact ../transfer_sparse ../transfer_contract ../transfer_equivalence "$base/"
cp ./*.lean "$base/transfer_equivalence/"
sed -e "s/Delivery18 Closure18)/Delivery18 Closure18 ${modules[*]})/" \
    -e 's/Equivalent audit/Unified audit/' \
    ../transfer_equivalence/check.sh > "$base/transfer_equivalence/check.sh"
grep -F "Closure18 ${modules[*]})" "$base/transfer_equivalence/check.sh"
bash "$base/transfer_equivalence/check.sh" | tee "$base/live-run.log"
python3 -B "$(pwd)/audit.py" --live "$base/live-run.log"
