"""Audit the published projections, or join private session replay to recorded forward costs.
No inference, model loading, source retrieval or generation of test predictions.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import price

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def lines(p):
    return [json.loads(x) for x in p.read_bytes().splitlines()]

def compact(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode()

def read(p):
    return json.loads(p.read_bytes())

def calls(rows, times):
    need(len(rows) == len(times) and 0 < len(rows) <= 18, "count")
    for i, (r, t) in enumerate(zip(rows, times), 1):
        need(i == t["id"] == r["id"], "unpaired calls")
        for key in ("call_bytes", "result_bytes", "tool_ns", "until_call_ns"):
            price.nat(t[key], key)
        if "result" in r:
            need(len(compact(r["call"])) == t["call_bytes"], "call bytes")
            size = len(compact(r["result"]))
        else:
            size = r["result_bytes"]
        need(size == t["result_bytes"], "response bytes")
    return dict(calls=len(rows), rejected=sum(r["status"] == "rejected" for r in rows),
                empty=sum(r["status"] == "empty" for r in rows),
                dispatch_ns=sum(r["tool_ns"] for r in times),
                result_bytes=sum(r["result_bytes"] for r in times))

def public():
    for line in (HERE/"FROZEN").read_text().splitlines():
        d, name = line.split("  ", 1)
        need(hashlib.sha256((HERE/name).read_bytes()).hexdigest() == d, "file digest")
    records = lines(HERE/"receipts.jsonl")
    need([r["route"] for r in records] == ["reason", "cite", "denied"], "route")
    a, b, c = records
    need(a["scope"] == b["scope"] != c["scope"], "permission scope")
    need(a["facts"] == b["facts"] and "facts" not in c, "outcome")
    need(a["audit"]["last"] != b["audit"]["last"], "repeated path")
    for rec in records:
        rs = rec["receipts"]
        denied = rec["authority"] == "no-verify"
        need(denied == (rec["route"] == "denied"), "permission group")
        need(rec["audit"] == dict(count=len(rs), last=rs[-1]["sha256"],
                                  verdict="review" if denied else "verified"), "audit projection")
        need(rs[-1]["op"] == ("defer" if denied else "submit") and rs[-1]["status"]=="ok", "terminal")
        for r in rs:
            for k in ("source", "law", "facts", "interval", "order", "reasons", "dockets"):
                if k in r["inputs"]:
                    j = r["inputs"][k]
                    need(type(j) is int and 0 < j < r["id"] and rs[j-1]["status"] == "ok", "parent")
    runs = []
    for file in ("meter.jsonl", "repeat-meter.jsonl"):
        for record, meter in zip(records, lines(HERE/file), strict=True):
            need(meter["route"] == record["route"], "route cost")
            parts = [meter[k] for k in ("control", "tools", "verification")]
            need(sum(p["cpu_ns"] for p in parts) == meter["cpu_ns"], "cpu")
            need(meter["wall_execution_ns"] + meter["wall_review_ns"] == meter["wall_ns"], "wall")
            need(max(p["max_rss_kib"] for p in parts) == meter["largest_process_kib"], "rss")
            need(all(meter[k] is None for k in ("model_tokens","model_cost","human_time","process_tree_peak")),
                 "no model measurements in these controls")
            entry = calls(record["receipts"], meter["calls"])
            need(entry["dispatch_ns"] <= meter["wall_execution_ns"], "tools counted twice")
            runs.append(dict(file=file, route=record["route"], cpu_ns=meter["cpu_ns"],
                             wall_ns=meter["wall_ns"], **entry))
    attacks = read(HERE/"challenge.json")
    need({k for k,v in attacks.items() if v=="wrong_fact"} == set(a["facts"]), "field attacks")
    need(len(attacks)==22 and all(v not in ("verified","ok") for v in attacks.values()), "negative controls")
    need(price.example() == read(HERE.parent/"price-counterexample.json"), "price counterexample")
    return dict(level="public projections only", runs=runs, field_checks=len(a["facts"]),
                negative_checks=len(attacks), language_model_runs=0, total_reduction_established=False)

def replay(root, access, directory):
    need(access in ("read","no-verify"), "access")
    # An independent process checks the original observations, not the projection.
    audit = json.loads(subprocess.check_output(
        [sys.executable, "-IB", HERE/"session.py", "audit", root, access, directory]))
    rows = lines(directory/"private.jsonl")
    stats = calls(rows, lines(directory/"calls.jsonl"))
    need(stats["calls"] == audit["count"] and rows[-1]["digest"] == audit["last"], "terminal digest")
    return rows, dict(**stats, scope=rows[0]["scope"], audit=audit)

def join(rows, forward):
    # Per-call cumulative cuts bind every logged forward to a receipt,
    # including failed and refused attempts, in observation order.
    need(set(forward) == {"cuts","quote"}, "forward log")
    q = forward["quote"]
    prev = 0
    for row, cut in zip(rows, forward["cuts"], strict=True):
        need(cut["digest"] == row["digest"], "wrong session")
        k = price.nat(cut["end"], "forward count")
        need(prev < k <= len(q["steps"]), "empty or missing attempt")
        need(any(s["logits"] > 0 for s in q["steps"][prev:k]), "no decision readout")
        prev = k
    need(prev == len(q["steps"]), "unassigned work")
    return q

def pair(root, access, left, right):
    a, x = replay(root, access, left)
    b, y = replay(root, access, right)
    need(x["scope"] == y["scope"], "mixed task or permission")
    p = price.compare(join(a, read(left/"forward.json")), join(b, read(right/"forward.json")))
    # A timing record cannot certify source isolation, the model, or completeness.
    for row, k in ((x, "baseline"), (y, "candidate")):
        side = p[k]
        row.update(route=side["route"], compute=side["totals"], measurements=side["measurements"])
    return dict(baseline=x, candidate=y,
                both_verified=all(s["audit"]["verdict"] == "verified" for s in [x,y]),
                scheduled_mac_delta=p["scheduled_mac_delta"],
                measured_deltas_if_supplied=p["measured_deltas_if_supplied"], total_reduction_established=False)

def main(args):
    if not args:
        return public()
    if args[0] == "replay" and len(args) == 4:
        return replay(Path(args[1]), args[2], Path(args[3]))[1]
    if args[0] == "pair" and len(args) == 5:
        return pair(Path(args[1]), args[2], Path(args[3]), Path(args[4]))
    raise SystemExit("ledger.py [replay ROOT ACCESS RUN | pair ROOT ACCESS BASELINE CANDIDATE]")

if __name__ == "__main__":
    print(json.dumps(main(sys.argv[1:]), sort_keys=True, indent=2))
