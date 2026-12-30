#!/usr/bin/env bash
# Read-only archive verification. No model training or new holdout queries.
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd)
export PYTHONPATH="$src/../ner${PYTHONPATH:+:$PYTHONPATH}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2
py=${PYTHON:-python3}
model="$LCA/models/ner-cn-v3"
base=$("$py" -B - "$1" "$LCA" "$src/.." <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1]).resolve()
if any(p.is_relative_to(Path(k).resolve()) for k in sys.argv[2:]):
    raise ValueError("choose new directory outside both repositories")
p.mkdir(mode=0o700)
print(p)
PY
)
cd "$base"
mkdir old scored
for arm in tune rows
do
    "$py" -B "$src/../ner/package_s1.py" "$model" "$src/../ner/results/$arm" "old/$arm"
done
"$py" -B "$src/package.py" rebuild "$model" models
"$py" -B "$src/../ner/package_s1.py" "$model" "$src/results/lex-8" sidecar
for stage in dev blind
do
    "$py" -B "$src/assessment.py" build "$stage" --out "$PWD/$stage"
done
"$py" -B "$src/receipts.py" unpack "$PWD"
node "$src/../ner/check_host.ts" > scored/host-check.json
cmp scored/host-check.json "$src/results/host-check.json"
"$py" -B "$src/judge.py" "$model" "$PWD" blind blindrun scored/blind light
"$py" -B "$src/judge.py" "$model" "$PWD" blind strictrun scored/strict strict
for stage in blind strict
do
    for key in summary.json scores.json.gz cases.json.gz costs.json.gz
    do
        cmp "scored/$stage/$key" "$src/results/$stage/$key"
    done
done
"$py" -B "$src/diagnose.py" "$model" "$PWD" scored
for key in diagnosis.json swaps.json.gz
do
    cmp "scored/$key" "$src/results/$key"
done
echo 'PASS: rebuilt 9 model files, verified standalone student, replayed 11 light and 2 strict arms, 9 layer audits'
