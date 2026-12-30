#!/usr/bin/env bash
# Use only an already installed standalone Lean 4.30.0. No Lake/elan actions.
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd)
file="$src/Capacity.lean"
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' "$file"; then
    exit 1
fi
echo 'Static forbidden-token check passed.'
if [[ -z "${LEAN_BIN:-}" ]]; then
    if ! command -v lean >/dev/null; then
        echo 'NOT CHECKED: no Lean executable on PATH.'
        exit 2
    fi
    LEAN_BIN=$(command -v lean)
fi
bin=$(realpath "$LEAN_BIN")
if [[ ! -x "$bin" || "$(basename "$bin")" != lean || "$bin" == */.elan/bin/* ]]; then
    echo 'NOT CHECKED: provide the path to an existing Lean compiler, without a toolchain manager.'
    exit 2
fi
"$bin" --version | grep -E 'version 4\.30\.0([ ,)]|$)'
source_file="$LCA/research/math-verify/lean/AnonMathVerify/DistillationBound.lean"
echo "8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1  $source_file" | sha256sum --check
dir=$(mktemp -d "${TMPDIR:-/tmp}/capacity.XXXXXXXX")
cd "$dir"
mkdir AnonMathVerify
cp "$source_file" AnonMathVerify/DistillationBound.lean
cp "$file" Capacity.lean
export LEAN_PATH="$PWD"
"$bin" -o AnonMathVerify/DistillationBound.olean AnonMathVerify/DistillationBound.lean
"$bin" -o Capacity.olean Capacity.lean
printf '%s\n' 'import Capacity' > Audit.lean
for name in separates packing bitFloor stableWinner chain pairedRegret imperfectMix
do
    echo "#print axioms Capacity.$name" >> Audit.lean
done
"$bin" Audit.lean | tee audit.log
if grep -q 'sorryAx' audit.log; then exit 1; fi
echo 'Lean check succeeded.'
