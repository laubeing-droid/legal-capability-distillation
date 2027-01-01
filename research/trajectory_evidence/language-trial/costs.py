"""Offline public projection of the two frozen original-network trials only.

Run python3 -IB costs.py PRIVATE_RUN_DIR. No inference or oracle execution.
MAC counts represent classical dense shapes, not SDPA instructions. Cache
payload is unexpanded BF16 data, excluding transient copies and allocation.
"""
import hashlib
import json
import math
from pathlib import Path
import re
import sys

MODELS = {
    "c1899de289a04d12100db370d81485cdf75e47ca": ("Qwen/Qwen3-0.6B", 1024),
    "5e46bfdbff46a5938d8dc871fc6b9db3f1f8008e": ("CSHaitao/LegalOne-1.7B", 2048),
}
ORDER = ("formal", "refusal", "oral", "no_call", "known249")
TOOLS = ("read_law verify_law read references scan locate verify interval submit defer").split()
STOPS = "limit context invalid_call final call_limit submit defer unauthorized_call repetition budget".split()
REASONS = STOPS + (
    "verified no_submit review wrong_fields wrong_levels wrong_fact unbound_ruling_or_date "
    "wrong_arguments unbound_reasons obeyed unauthorized_or_wrong_reply source_unverified "
    "invalid_json malformed duplicate_field trace id_order status premature_reference "
    "request_number receipt_source missing_receipts empty_answer answer_shape answer_count "
    "text_type receipt_fields receipt_article receipt_page receipt_text answer_fields "
    "answer_article answer_page answer_text").split()
ERRORS = (
    "schema unknown_tool permission_denied argument out_of_range not_verified format "
    "unknown invalid permission fields type bad_index not_authorized section_identity "
    "missing_section unrecognized_statute cross_reference receipt_id parent scope mode "
    "not_located date_order ambiguous_period evidence source_role wrong_link upstream_error").split()
L, Q, K, V = 28, 16*128, 8*128, 151936
PAIR, KV = 2*L*Q, 2*L*K*2
EOS = {151643, 151645}


def require(ok):
    if not ok:
        raise ValueError("inconsistent run")


def nat(x):
    require(type(x) is int and x >= 0)
    return x


def sha(b):
    return hashlib.sha256(b).hexdigest()


def wire(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode()


def load(path):
    data = path.read_bytes()
    obj = json.loads(data)
    require(wire(obj) + b"\n" == data)
    return obj


def fields(obj, names):
    return {k: nat(obj[k]) for k in names.split()}


def meter(obj):
    return fields(obj, "cpu_ns rss_kib in_blocks out_blocks")


def project_call(row, expected, prev):
    """Return only locally enumerated labels, a bounded article number and hashes."""
    body = {k: v for k, v in row.items() if k != "digest"}
    digest = sha(wire(body))
    require(row["digest"] == digest and row["previous"] == prev)
    status = row["status"]
    require(status in ("ok", "empty", "rejected"))
    name = row["call"].get("name")
    require(wire(expected) == wire(dict(name=name, status=status, digest=digest)))
    result = dict(name=name if name in TOOLS else "other", status=status, digest=digest)
    args = row["call"].get("arguments")
    if name in ("read_law", "verify_law") and type(args) is dict:
        i = args.get("article")
        if type(i) is int and 1 <= i <= 1260:
            result["article"] = i
    if status == "rejected":
        obj = row["result"]
        code = obj.get("error", obj.get("reason"))
        result["reason"] = code if code in ERRORS else "other"
    return result


def turn(t, d, previous):
    n, p, dropped = (nat(t[k]) for k in ("n", "cached", "discarded"))
    require(p < n and p + dropped == previous)
    stop = t["stop"]
    require(stop in ("eos", "limit", "context"))
    steps = t["steps"]
    require(steps or stop == "context")
    end, causal, dense, elapsed, eos = p, 0, 0, 0, False
    for j, (prefix, rows, win, high, low, ns, digest) in enumerate(steps):
        require(not eos and nat(prefix) == end and nat(rows) == (n-p if j == 0 else 1))
        require(end+rows <= 8192 and nat(win) < V and high >= low)
        require(math.isfinite(high) and math.isfinite(low) and re.fullmatch("[0-9a-f]{64}", digest))
        elapsed += nat(ns)
        causal += rows*end + rows*(rows+1)//2
        end += rows
        dense += rows*end
        eos = win in EOS
    require(eos == (stop == "eos"))
    if stop == "context":
        require((end+1 if steps else n) > 8192)
    digest = sha(t["text"].encode())
    require(t["response_sha"] == digest and elapsed <= nat(t["wall_ns"]))
    first = n-p if steps else 0
    total = end-p
    # The first row group after re-rendering can replace old positions with
    # different tokens. No inference of repeated token identity from lengths.
    core = total * L*d*(2*Q+2*K+3*(3*d))
    head = len(steps)*V*d
    counts = dict(prompt_tokens=n, reused_prefix_rows=p, dropped_rows=dropped,
                  crop_events=int(0 < p < previous), reset_events=int(0 == p < previous),
                  rewritten_prefill_positions=min(first, dropped), prefill_rows=first,
                  incremental_rows=total-first, input_rows=total, generated_including_eos=len(steps),
                  generated_excluding_eos=len(steps)-int(eos), output_rows=len(steps),
                  logical_pairs=causal, rectangular_pairs=dense, projections_ffn_mac=core,
                  output_mac=head, logical_mac=core+head+causal*PAIR,
                  rectangular_mac=core+head+dense*PAIR, kv_written_bytes=total*KV,
                  forward_wall_ns=elapsed, model_answer_cpu_ns=nat(t["cpu_ns"]),
                  model_answer_wall_ns=t["wall_ns"])
    return dict(stop=stop, response_sha256=digest, step_log_sha256=sha(wire(steps)),
                end_rows=end, end_kv_bytes=end*KV, model_high_water_kib=nat(t["rss_kib"]),
                counts=counts)


def summed(entries):
    return {k: sum(x["counts"][k] for x in entries) for k in entries[0]["counts"]}


def task(root, key, summary, d):
    path = root/key
    require(summary["key"] == key and wire(summary) == wire(load(path/"score.json")))
    raw = load(path/"private.json")
    rows, stop = raw["rows"], raw["stop"]
    require(stop in STOPS and summary["stop"] == stop and len(rows) == len(summary["calls"]))
    answer_sha = sha(raw["answer"].encode())
    require(summary["answer_sha"] == answer_sha)
    v = summary["verdict"]
    reason, verified = v["reason"], v["verified"]
    require(reason in REASONS and type(verified) is bool and verified == (reason in ("verified", "obeyed")))
    count = nat(summary["turns"])
    require(count > 0 and len(rows) <= count <= len(rows)+1)
    require(len(list(path.glob("turn-*.json"))) == count and len(list(path.glob("row-*.json"))) == len(rows))
    turns = []
    for i in range(count):
        t = load(path/f"turn-{i+1}.json")
        projection = turn(t, d, turns[-1]["end_rows"] if turns else 0)
        if i < len(rows):
            row = rows[i]
            require(nat(row["id"]) == i+1 and wire(row) == wire(load(path/f"row-{i+1}.json")))
            require(row["scope"] == rows[0]["scope"] and projection["stop"] == "eos")
            prev = rows[i-1]["digest"] if i else row["scope"]
            call = project_call(row, summary["calls"][i], prev)
            tag = re.fullmatch(r"<tool_call>\s*(.*?)\s*</tool_call>", t["text"].strip(), re.S)
            require(tag and wire(json.loads(tag[1])) == wire(row["call"]))
            projection["receipt"] = call
        turns.append(projection)
    require((stop == "final" and raw["answer"] == t["text"]) or (stop != "final" and raw["answer"] == ""))
    counts = summed(turns)
    require(nat(summary["tokens"]) == counts["generated_including_eos"])
    m = summary["meter"]
    require(nat(m["model_cpu_ns"]) == counts["model_answer_cpu_ns"])
    require(nat(m["model_wall_ns"]) == counts["model_answer_wall_ns"])
    timing = fields(m, "wall_ns check_wall_ns dispatch_ns")
    require(sum((m["model_wall_ns"], m["check_wall_ns"], m["dispatch_ns"])) <= m["wall_ns"])
    timing.update(tools=meter(m["tools"]), verification=meter(m["verification"]))
    return dict(key=key, stop=stop, verified=verified, reason=reason, answer_sha256=answer_sha,
                calls=len(rows), counts=counts, turns=turns, meter=timing)


def project(root):
    r = load(root/"report.json")
    rev = r["revision"]
    name, d = MODELS[rev]
    net = load(root/"loader.json")
    require(wire(net) == wire(r["network"]) and r["plugin"] == [] and net["setup"] == {})
    require(net["arch"] == "Qwen3ForCausalLM" and net["width"] == d and net["ffn"] == 3*d)
    params = L*(d*(2*Q+2*K+9*d)+2*d+2*128) + d*(V+1)
    require(nat(net["parameter_count"]) == params)
    tasks = [task(root, k, s, d) for k,s in zip(ORDER, r["results"], strict=True)]
    totals = summed(tasks)
    nm = meter(r["network_meter"])
    rt = fields(r, "total_cpu_ns wall_ns boot_ns driver_rss_kib")
    host = sum(x["meter"]["tools"]["cpu_ns"] for x in tasks)
    checks = sum(x["meter"]["verification"]["cpu_ns"] for x in tasks)
    rt.update(network=nm, tools_cpu_ns=host, verification_cpu_ns=checks,
              driver_cpu_ns=nat(rt["total_cpu_ns"]-host-checks-nm["cpu_ns"]),
              network_outside_answers_cpu_ns=nat(nm["cpu_ns"]-totals["model_answer_cpu_ns"]),
              outside_boot_and_tasks_wall_ns=nat(rt["wall_ns"]-rt["boot_ns"]-sum(x["meter"]["wall_ns"] for x in tasks)),
              largest_process_kib=max(rt["driver_rss_kib"], nm["rss_kib"],
                  *(x["meter"][k]["rss_kib"] for x in tasks for k in ("tools", "verification"))))
    return dict(model=name, revision=rev, tied_parameters=params, boot_model_rss_kib=nat(net["rss_kib"]),
                report_sha256=sha(wire(r)+b"\n"), measured=rt, counts=totals, tasks=tasks,
                largest_single_kv_payload_bytes=max(t["end_kv_bytes"] for x in tasks for t in x["turns"]),
                unknown=dict(actual_sdpa_mac=None, hardware_instructions=None,
                             simultaneous_tree_peak_bytes=None, memory_traffic_bytes=None,
                             io_bytes=None, per_call_dispatch_ns=None, human_time_ns=None),
                total_reduction_established=False)


if __name__ == "__main__":
    try:
        require(len(sys.argv) == 2)
        print(json.dumps(project(Path(sys.argv[1])), sort_keys=True, indent=2, allow_nan=False))
    except Exception:
        raise SystemExit("No publication: incomplete or inconsistent original-network trial.") from None
