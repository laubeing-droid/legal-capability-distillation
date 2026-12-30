#!/usr/bin/env bash
# Offline only. Pin LCA and restore its authorized LFS file before using this script.
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd -P)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2
export LCA=$(cd "${LCA:?set LCA to read-only LCA checkout}" && pwd -P)
py=${PYTHON:-python3}
model=$LCA/models/ner-cn-v3
dest=$(realpath -m "${2:?expected command and output path}")
case "$dest/" in "$LCA/"*|"$src/"*) echo "output must be separate" >&2; exit 2;; esac
arms=(pilot gold silver matched mix flat mask)
run() { "$py" -B "$src/$@"; }
verify(){
  (cd "$src/.." && sha256sum --quiet --check ner/results/SHA256SUMS)
  test "$(git -C "$LCA" rev-parse HEAD)" = d00f7a3f72add414946a770724993a7ca4ad2f58
}
build(){
  mkdir "$dest"
  for arm in "${arms[@]}"; do
    run package_s1.py "$model" "$src/results/$arm" "$dest/exp-$arm"
  done
}
fit(){
  mkdir "$dest"
  run teacher.py "$model" "$dest/probe"
  run distill_inputs.py "$model" "$dest/data"
  for arm in "${arms[@]}"; do
    mode=$arm; n=4096; epochs=24
    if [[ $arm == pilot ]]; then mode=mix; n=256; epochs=8; fi
    run s1.py "$model" "$dest/data" "$dest/$arm" "$mode" "$n" "$epochs"
    run export.py "$model" "$dest/$arm" "$dest/exp-$arm"
    # Reuse the pinned tokenizer only. It must still pass native file verification.
    for f in vocab.txt tokenizer_config.json special_tokens_map.json; do
      cp "$model/$f" "$dest/exp-$arm/"
    done
    cmp "$src/results/$arm/manifest.json" "$dest/exp-$arm/manifest.json"
  done
  run diagnostics.py "$model" "$dest/data" "$src/results/mix" "$dest/diagnostics.json"
}
predict(){
  local inputs="$dest/holdout/inputs.jsonl"
  local out="$dest/trial"
  mkdir "$out"
  for a in teacher "${arms[@]}"; do
    local asset=$dest/exp-$a
    if [[ $a == teacher ]]; then asset=teacher; fi
    run infer.py "$model" "$asset" "$inputs" "$out/$a"
  done
  S1_COST=1 node "$src/rules.ts" < "$inputs" > "$out/rules.jsonl" 2> "$out/rules_cost.json"
  run native_check.py "$model" "$inputs" "$out" "$out/native.json"
}
score(){
  run evaluate.py "$model" "$dest/holdout" "$dest/trial" "$dest/scored"
  run relations.py "$model" "$dest/holdout" "$dest/trial" "$dest/scored/relations.json"
}
case "${1:-}" in
  build) verify; build;;
  fit) verify; fit;;
  predict) verify; predict;;
  score) verify; score;;
  benchmark)
    verify
    build
    run holdout.py build --source "$LCA" --out "$dest/holdout"
    predict
    score
    ;;
  *) echo "Usage: bash ner/reproduce.sh {build|fit|predict|score|benchmark} OUT" >&2; exit 2;;
esac
