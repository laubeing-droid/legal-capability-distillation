#!/usr/bin/env bash
# Fixed input trees from 98dc8b1bcb7a0a931f2d1ae8391f93e3d4a064f5.
# Only build committed files, even on a machine with untracked build outputs.
set -euo pipefail
umask 077
unset LEAN_PATH PYTHONOPTIMIZE PYTHONPATH
cd "$(git rev-parse --show-toplevel)"
export LEAN_BIN="$(realpath "$LEAN_BIN")" LCA="$(realpath "$LCA")"
export PATH="$(dirname "$LEAN_BIN"):$PATH"
"$LEAN_BIN" --version | grep -F 'version 4.30.0,'
echo "8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1  $LCA/research/math-verify/lean/AnonMathVerify/DistillationBound.lean" | sha256sum -c
root=$(mktemp -d)
root=$(realpath "$root")
names=(capacity controlled trajectory_controlled transfer_compact transfer_contract transfer_equivalence transfer_math transfer_refinement transfer_sparse transfer_unified)
git ls-tree HEAD:research -- "${names[@]}" > "$root/trees"
echo "59a86b08259b1ee9a15ce60a4ab9060fbe35083abc5f80c85c5cd9aa0736a9bb  $root/trees" | sha256sum -c
git archive HEAD:research -- "${names[@]}" | tar -xf - -C "$root"
cd "$root/trajectory_controlled"
sha256sum -c SHA256SUMS
(cd rectified && sha256sum -c SHA256SUMS)
if [[ "$#" == 1 && "$1" == --inputs-only ]]; then echo A_FROZEN_INPUTS_OK; exit 0; fi
test "$#" = 0
bash rectified/check.sh | tee "$root/full.log"
grep -Fx 'A_KERNEL_REPLAY_OK' "$root/full.log"
grep -Fx 'A_RECTIFIED_KERNEL_REPLAY_OK' "$root/full.log"
test "$(grep -c '^Build directory ' "$root/full.log")" = 1
out=$(sed -n 's/^Build directory //p' "$root/full.log")
cmp "$out/ReviewA.out" local-axioms.txt
cmp "$out/Amended.out" rectified/local-axioms.txt
echo "42368ffce991e841387fe938ee9bac0fd804379f0c40bae93f8a6c9480ad3305  $out/audit.log" | sha256sum -c
sha256sum "$out/audit.log" "$out/ReviewA.out" "$out/Amended.out"
echo "A_FROZEN_OUTPUTS_OK 1064 1120 1211"
