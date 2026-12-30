#!/usr/bin/env bash
# Lean 4.30.0 only. Use the dependency already checked by the capacity step.
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd)
modules=(Controlled Contracts Reach Trajectory Hinges Joint Closure)
for mod in "${modules[@]}"; do
    test -f "$src/$mod.lean"
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' "$src/$mod.lean"; then exit 1; fi
done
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
lca=${LCA:-"${RUNNER_TEMP:?set LCA to the existing local source}/lca-source"}
original="$lca/research/math-verify/lean/AnonMathVerify/DistillationBound.lean"
echo "8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1  $original" | sha256sum --check
dir=$(mktemp -d)
echo "Build directory $dir"
cd "$dir"
mkdir AnonMathVerify
cp "$original" AnonMathVerify/DistillationBound.lean
cp "$src/../capacity/Capacity.lean" .
for mod in "${modules[@]}"; do cp "$src/$mod.lean" .; done
export LEAN_PATH="$PWD"
# Keep inspectable primary compiler output even when the raw log host is unavailable.
report() {
    local kind=$1 title=$2 line
    if [[ "${GITHUB_ACTIONS:-}" != true ]]; then return; fi
    line=$(head -c 48000 "$3")
    line=${line//'%'/'%25'}
    line=${line//$'\r'/'%0D'}
    line=${line//$'\n'/'%0A'}
    echo "::$kind title=$title::$line"
}
compile() {
    local mod=$1
    if ! "$bin" -o "$mod.olean" "$mod.lean" >"$mod.txt" 2>&1; then
        cat "$mod.txt"
        report error "Lean $mod" "$mod.txt"
        return 1
    fi
    cat "$mod.txt"
}
compile AnonMathVerify/DistillationBound
compile Capacity
failed=0
for mod in "${modules[@]}"; do compile "$mod" || failed=1; done
if ((failed)); then exit 1; fi
{
    echo 'import Capacity'
    for mod in "${modules[@]}"; do echo "import $mod"; done
    grep '^#print axioms ' AnonMathVerify/DistillationBound.lean
    for mod in Capacity "${modules[@]}"; do
        awk -v ns="$mod" '/^theorem / { print "#print axioms " ns "." $2 }' "$mod.lean"
    done
} > Audit.lean
if ! "$bin" Audit.lean > audit.log 2>&1; then
    cat audit.log
    report error "Lean audit" audit.log
    exit 1
fi
cat audit.log
if grep -q 'sorryAx' audit.log; then exit 1; fi
while read -r name; do
    grep -Fq "'$name'" audit.log || { echo "missing axiom result $name"; exit 1; }
done < <(awk '/^#print axioms /{print $3}' Audit.lean)
# GitHub truncates an annotation at 4096 characters. Split on whole lines.
split -l 16 -d audit.log axiom-part-
for chunk in axiom-part-*; do
    test "$(wc -c <"$chunk")" -lt 4096
    report notice "Lean axiom audit ${chunk##*-}" "$chunk"
done
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    { echo '### Lean 4.30.0'; echo '~~~'; cat audit.log; echo '~~~'; } >>"$GITHUB_STEP_SUMMARY"
fi
echo "Checked $(grep -c '^#print axioms ' Audit.lean) declarations."
