#!/usr/bin/env bash
# Second phase only. Use the output directory of the preceding clean build.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
src="$PWD"
export PATH="$(dirname "$LEAN_BIN"):$PATH"
"$LEAN_BIN" --version | grep -E 'version 4\.30\.0([ ,)]|$)'
mods=(TraceA TransferA RunA JointA WitnessA)
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" = "${#mods[@]}"
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|True|opaque|extern|implemented_by|run_tac|elab|macro)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
cd "$1"
export LEAN_PATH="$PWD"
echo '42368ffce991e841387fe938ee9bac0fd804379f0c40bae93f8a6c9480ad3305  audit.log' | sha256sum -c
for m in "${mods[@]}"; do
  test ! -e "$m.olean"
  cp "$src/$m.lean" .
  "$LEAN_BIN" -o "$m.olean" "$m.lean" 2>&1 | tee "$m.out"
  test ! -s "$m.out"
done
{
  grep "^import " Audit.lean
  echo 'import WitnessA'
  grep '^#print axioms ' Audit.lean
  for m in "${mods[@]}"; do
    awk -v ns="$m" '/^theorem / {print "#print axioms " ns "." $2}' "$m.lean"
  done
} > ReviewA.lean
"$LEAN_BIN" ReviewA.lean > ReviewA.out
python3 -B - <<'PY'
import re
from pathlib import Path
old = Path("audit.log").read_bytes()
raw = Path("ReviewA.out").read_bytes()
assert raw.startswith(old)
names = re.findall(r'^#print axioms (\S+)$', Path("ReviewA.lean").read_text(), re.M)
seen = []
for row in re.sub(r',\n\s+', ', ', raw.decode()).splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", row)
    assert m, row
    seen.append(m[1])
    if m[2]:
        assert set(m[2].split(', ')) <= {'propext','Quot.sound','Classical.choice'}
assert len(set(names)) == len(names) and names == seen
print(raw[len(old):].decode(), end='')
print('A_LOCAL_AUDIT',len(names),len(names)-1064)
PY
leanchecker --fresh -v WitnessA
echo 'A_KERNEL_REPLAY_OK'
