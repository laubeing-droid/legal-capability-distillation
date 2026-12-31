#!/usr/bin/env bash
# Same local sources, compiler and external source digest as the frozen base.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
export LEAN_BIN="${LEAN_BIN:-$(command -v lean)}"
export PATH="$(dirname "$LEAN_BIN"):$PATH"
"$LEAN_BIN" --version | grep -E 'version 4\.30\.0([ ,)]|$)'
log=$(mktemp)
bash ../transfer_unified/check.sh | tee "$log"
grep -F 'LIVE_AUDIT_OK 8 1064 427 ' "$log"
dir=$(sed -n 's/^Build directory //p' "$log")
test -d "$dir"
bash check-added.sh "$dir"
