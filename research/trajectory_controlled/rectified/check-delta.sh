#!/usr/bin/env bash
# Stage two. Use a clean output directory from the 1120-declaration build.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
src=$PWD
export PATH="$(dirname "$LEAN_BIN"):$PATH"
"$LEAN_BIN" --version | grep -E 'version 4\.30\.0([ ,)]|$)'
mods=(FailureA InduceA DynamicA LearnedA ResourceA ClosureA)
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = "${#mods[@]}"
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|True|opaque|extern|implemented_by|run_tac|elab|macro)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
cd "$1"
export LEAN_PATH="$PWD"
echo '6d5fdd2299bc20c2b615e61edb16843e751e1ad9c741ee083bafcd85b35368e3  ReviewA.out' | sha256sum -c
cmp ReviewA.out "$src/../local-axioms.txt"
for m in "${mods[@]}"; do
  test ! -e "$m.olean"
  cp "$src/$m.lean" .
  "$LEAN_BIN" -j2 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.out"
  test ! -s "$m.out"
done
{
  grep '^import ' ReviewA.lean
  for m in "${mods[@]}"; do echo "import $m"; done
  grep '^#print axioms ' ReviewA.lean
  for m in "${mods[@]}"; do
    awk -v ns="$m" '/^theorem / {print "#print axioms " ns "." $2}' "$m.lean"
  done
} > Amended.lean
"$LEAN_BIN" Amended.lean > Amended.out || { cat Amended.out; exit 1; }
python3 -B - <<'PY'
import hashlib, re
from pathlib import Path
old = Path("ReviewA.out").read_bytes()
raw = Path("Amended.out").read_bytes()
assert raw.startswith(old)
names = re.findall(r'^#print axioms (\S+)$', Path("Amended.lean").read_text(), re.M)
seen = []
for row in re.sub(r',\n\s+', ', ',raw.decode()).splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",row)
    assert m,row
    seen.append(m[1])
    if m[2]:
        assert set(m[2].split(', ')) <= {'propext','Quot.sound','Classical.choice'}
assert len(set(names)) == len(names) and names == seen
assert len(seen)==1211 and seen[-1]=='ClosureA.compared'
print(raw[len(old):].decode(),end='')
print('A_RECTIFIED_AUDIT',len(names),len(names)-1120,hashlib.sha256(raw).hexdigest())
PY
leanchecker --fresh -v ClosureA
echo 'A_RECTIFIED_KERNEL_REPLAY_OK'
