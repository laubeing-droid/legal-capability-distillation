#!/bin/bash
set -euo pipefail
umask 077
group=$1
base=$(realpath "$2")
out="$base/$group"
mkdir "$out"
python3 -B prepare.py /workspace/b4-original "$out/work"
python3 -B stage.py "$out/work" /workspace/b5-sources "$group"
shift 2
for mode in "$@"; do
    (cd "$out/work" && python3 -B batch.py "../$mode" "$mode")
    python3 -B audit_batch.py "$out/work" "$out/$mode" "$out/$mode.json"
done
