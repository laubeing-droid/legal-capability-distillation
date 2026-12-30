#!/usr/bin/env bash
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd)
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' "$src/Controlled.lean" "$src/Contracts.lean"; then exit 1; fi
echo 'Static source filter passed. This is not a compiler result.'
if [[ -z "${LEAN_BIN:-}" ]]; then
    if ! command -v lean >/dev/null; then
        echo 'NOT CHECKED: no Lean executable on PATH.'
        exit 2
    fi
    LEAN_BIN=$(command -v lean)
fi
bin=$(realpath "$LEAN_BIN")
if [[ ! -x "$bin" || "$(basename "$bin")" != lean || "$bin" == */.elan/bin/* ]]; then
    echo 'NOT CHECKED: use an existing standalone compiler, not a toolchain manager.'
    exit 2
fi
"$bin" --version | grep -E 'version 4\.30\.0([ ,)]|$)'
dir=$(mktemp -d)
echo "Build directory $dir"
cd "$dir"
cp "$src/Controlled.lean" "$src/Contracts.lean" .
export LEAN_PATH="$PWD"
"$bin" -o Controlled.olean Controlled.lean
"$bin" -o Contracts.olean Contracts.lean
echo 'import Contracts' > Audit.lean
for name in necessary descends commonResponse frame twoPass positiveGain signedPass hinge recoverHeads delayed; do
    echo "#print axioms Controlled.$name" >> Audit.lean
done
for name in logDiameter localEqualsFull certifiedChoice retryStable compatibleCuts replacePair protectedRead fundedRetry; do
    echo "#print axioms Contracts.$name" >> Audit.lean
done
"$bin" Audit.lean | tee audit.log
if grep -q 'sorryAx' audit.log; then exit 1; fi
echo 'Compiled and inspected. Check the printed axioms before accepting.'
