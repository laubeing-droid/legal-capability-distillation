#!/bin/bash
set -euo pipefail
umask 077
group=$1
base=$(realpath "$2")
out="$base/$group"
mkdir "$out"
python3 -B prepare.py /workspace/b4-original "$out/work"
python3 -B stage_six.py "$out/work" /workspace/b6-discovery "$group"
shift 2
if [ "$#" = 0 ]; then
  set -- compiled input stationary shift chars order nearest no_repair normalize_first wording2 wording3
fi
for mode in "$@"; do
    python3 -B - "$out/work" "$mode" <<'PY'
from stage_six import QUESTIONS
from pathlib import Path
import sys,json
path=Path(sys.argv[1])/'jobs.local.json'
jobs=json.loads(path.read_bytes())
for task in jobs:
    q=QUESTIONS[{'wording2':1,'wording3':2,'bounded_plain':1,'bounded_short':2}.get(sys.argv[2],0)]
    task['questions']=q[:len(task['questions'])]
path.write_text(json.dumps(jobs,ensure_ascii=False))
PY
    (cd "$out/work" && python3 -B batch.py "../$mode" "$mode")
    cp "$out/work/jobs.local.json" "$out/$mode/jobs.json"
    python3 -B audit_batch.py "$out/work" "$out/$mode" "$out/$mode.json"
done
