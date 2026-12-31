"""Malformed joins only. There is no model measurement in this test."""
import sys
from copy import deepcopy
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
import ledger

rows = [dict(digest=r["sha256"]) for r in ledger.lines(here/"receipts.jsonl")[1]["receipts"]]
indices = [dict(digest=r["digest"], end=i) for i,r in enumerate(rows,1)]
for op in ("final_digest", "missing", "extra", "empty", "backwards", "body", "tail", "crossed"):
    cuts = deepcopy(indices)
    # Incomplete fields intentionally insufficient for pricing or inference.
    steps = [{"logits":1} for _ in rows]
    if op == "final_digest":
        cuts[-1]["digest"] = "0"*64
    elif op == "missing":
        cuts.pop()
    elif op == "extra":
        cuts.append(cuts[-1])
    elif op == "empty":
        cuts[0]["end"] = 0
    elif op == "backwards":
        cuts[3]["end"] = 2
    elif op == "body":
        steps[4]["logits"] = 0
    elif op == "tail":
        steps.append({"logits":1})
    elif op == "crossed":
        cuts[0], cuts[1] = cuts[1], cuts[0]
    try:
        ledger.join(rows, {"cuts":cuts, "quote":{"steps":steps}})
    except ValueError as exc:
        print(op, str(exc))
    else:
        raise RuntimeError("did not reject "+op)
