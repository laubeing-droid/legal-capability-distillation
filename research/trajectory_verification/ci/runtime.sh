#!/usr/bin/env bash
set -euo pipefail
archive="$RUNNER_TEMP/lean-4.30.0-linux.tar.zst"
curl --fail --location --retry 2 --output "$archive" https://github.com/leanprover/lean4/releases/download/v4.30.0/lean-4.30.0-linux.tar.zst
echo "4dad74141c2c119ca1aa626656be83b8e14238afba97271fd7bf1eb3f081b319  $archive" | sha256sum -c
tar --zstd -xf "$archive" -C "$RUNNER_TEMP"
lean="$RUNNER_TEMP/lean-4.30.0-linux/bin/lean"
"$lean" --version | grep -F 'version 4.30.0,'
echo "LEAN_BIN=$lean" >> "$GITHUB_ENV"
echo "$(dirname "$lean")" >> "$GITHUB_PATH"
if [[ $1 == build ]]; then
  lca="$RUNNER_TEMP/lca-source"
  dep="$lca/research/math-verify/lean/AnonMathVerify/DistillationBound.lean"
  mkdir -p "$(dirname "$dep")"
  curl --fail --location --retry 2 --output "$dep" https://raw.githubusercontent.com/laubeing-droid/legal-cn-anonymizer/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean
  echo "8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1  $dep" | sha256sum -c
  echo "LCA=$lca" >> "$GITHUB_ENV"
fi
