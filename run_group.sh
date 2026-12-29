#!/bin/bash
set -euo pipefail
modes=(compiled input stationary chars order shift fixed no_repair)
case "$1" in
  G) modes+=(no_projection no_verify);;
  H) modes+=(no_guard);;
  M) modes=(compiled input stationary chars order shift no_calculator);;
  I) modes=(compiled input stationary chars order shift fixed alternative);;
  R) modes+=(no_guard no_verify);;
  *) exit 2;;
esac
bash experiment.sh "$1" "$2" "${modes[@]}"
