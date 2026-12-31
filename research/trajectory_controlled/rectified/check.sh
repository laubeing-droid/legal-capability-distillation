#!/usr/bin/env bash
# Full verifier. Requires the same compiler and source tree as the frozen parent.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
export LEAN_BIN="${LEAN_BIN:-$(command -v lean)}"
export PATH="$(dirname "$LEAN_BIN"):$PATH"
(cd .. && sha256sum -c SHA256SUMS)
log=$(mktemp)
bash ../check.sh | tee "$log"
grep -Fx 'A_KERNEL_REPLAY_OK' "$log"
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
bash check-delta.sh "$dir"
