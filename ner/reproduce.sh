#!/usr/bin/env bash
# Offline only. Pin LCA and restore its authorized LFS file before using this script.
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd -P)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2
LCA=$(cd "${LCA:?set LCA to read-only LCA checkout}" && pwd -P)
export LCA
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
  for arm in "${arms[@]}" tune rows; do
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
  run context_data.py "$model" "$dest/extra"
  run refine.py "$model" "$dest/data" "$dest/extra" "$dest/tune"
  run export.py "$model" "$dest/tune" "$dest/exp-tune"
  cmp "$src/results/tune/manifest.json" "$dest/exp-tune/manifest.json"
  for f in vocab.txt tokenizer_config.json special_tokens_map.json; do
    cp "$model/$f" "$dest/exp-tune/"
  done
  run row_data.py "$model" "$dest/rows-data"
  run row_fit.py "$model" "$dest/data" "$dest/rows-data" "$dest/rows"
  run export.py "$model" "$dest/rows" "$dest/exp-rows"
  cmp "$src/results/rows/manifest.json" "$dest/exp-rows/manifest.json"
  for f in vocab.txt tokenizer_config.json special_tokens_map.json; do
    cp "$model/$f" "$dest/exp-rows/"
  done
  run diagnostics.py "$model" "$dest/data" "$src/results/mix" "$dest/diagnostics.json"
}
predict(){
  local suffix=${1:-}
  local inputs="$dest/holdout$suffix/inputs.jsonl"
  local out="$dest/trial$suffix"
  local selected=("${arms[@]}")
  if [[ $suffix == 2 ]]; then selected=(matched mix mask tune); fi
  if [[ $suffix == 3 ]]; then selected=(matched mix mask tune rows); fi
  mkdir "$out"
  for a in teacher "${selected[@]}"; do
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
  predict2) verify; predict 2;;
  score2) verify; run evaluate.py "$model" "$dest/holdout2" "$dest/trial2" "$dest/scored2";;

  predict3) verify; predict 3;;
  score3) verify; run evaluate.py "$model" "$dest/holdout3" "$dest/trial3" "$dest/scored3";;
  benchmark)
    verify
    build
    run holdout.py build --source "$LCA" --out "$dest/holdout"
    run holdout2.py build --out "$dest/holdout2"
    run holdout3.py build --out "$dest/holdout3"
    predict
    predict 2
    predict 3
    score
    run evaluate.py "$model" "$dest/holdout2" "$dest/trial2" "$dest/scored2"
    run evaluate.py "$model" "$dest/holdout3" "$dest/trial3" "$dest/scored3"
    run batch_check.py "$model" "$dest" "$dest/batch.json"
    run collision.py "$model" "$dest/exp-tune" "$dest/collision.json"
    run row_check.py "$model" "$dest/exp-rows" "$dest/row_check.json"
    ;;
  *) echo "Usage: bash ner/reproduce.sh {build|fit|predict|score|predict2|score2|predict3|score3|benchmark} OUT" >&2; exit 2;;
esac
