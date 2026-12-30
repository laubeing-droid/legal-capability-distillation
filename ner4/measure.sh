#!/usr/bin/env bash
# Serial measurements. Empty output directories protect previous trials.
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd)
export PYTHONPATH="$src/../ner${PYTHONPATH:+:$PYTHONPATH}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2
py=${PYTHON:-python3}
model="$LCA/models/ner-cn-v3"
cd "$1"
mkdir blindrun strictrun kilo
for a in rules teacher tune rows natural-12 free-8 lex-8 shuffled-8 long-8 wide-8 pilot-8
do
    "$py" -B "$src/predict.py" "$model" "$PWD" "$a" blind "blindrun/$a" 2 light
done
for a in teacher lex-8
do
    "$py" -B "$src/predict.py" "$model" "$PWD" "$a" blind "strictrun/$a" 1 strict
done
for a in rules tune lex-8 teacher
do
    "$py" -B "$src/predict.py" "$model" "$PWD" "$a" kilo "kilo/$a" 1 light
done
