"""Qwen3-0.6B forward ledger. Standard library only. No inference.
Input is one JSON quote, or {"baseline": {...}, "candidate": {...}}.
Run --example for deliberately synthetic counterexamples only.
"""
import json
import sys

D, H, KV, HEAD, M, L, V, LIMIT = 1024, 16, 8, 128, 3072, 28, 151936, 40960
Q, K = H * HEAD, KV * HEAD
QKVO = L * D * (2*Q + 2*K)
PAIR = 2 * L * Q
FFN = 3 * D * L * M
TABLE = V * D
NORMS = L * (2*D + 2*HEAD) + D
PARAMS = QKVO + FFN + TABLE + NORMS
KV_PER = 2 * L * K
STAGES = ("build", "certificate", "execution", "callbacks", "tools", "verification")
COUNTERS = ("wall_ns", "peak_bytes", "asset_bytes", "io_read_bytes", "io_write_bytes",
            "memory_traffic_bytes", "human_ns")
FIELDS = {"lane", "phase", "prefix", "rows", "logits", "padded_prefix",
          "padded_rows", "attention", "cache", "body_only"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def nat(n, name):
    require(type(n) is int and n >= 0, name + " must be a nonnegative integer")
    return n


def payload(elements, bits):
    if bits is None:
        return None
    require(nat(bits, "element bits") > 0, "zero width")
    return (elements * bits + 7) // 8


def measured(receipt):
    """Unknown is represented by null. CPU buckets must be disjoint."""
    r = {} if receipt is None else receipt
    require(type(r) is dict, "measurement object")
    fields = [s + "_cpu_ns" for s in STAGES] + list(COUNTERS)
    require(not set(r).difference(fields), "unrecognized measurement")
    result = {f: None if r.get(f) is None else nat(r[f], f) for f in fields}
    amounts = [result[s + "_cpu_ns"] for s in STAGES]
    result["cpu_ns"] = None if None in amounts else sum(amounts)
    result["missing"] = [f for f in fields if result[f] is None]
    return result


def quote(steps, removed, *, attention="unknown", weight_bits=None, kv_bits=None,
          activation_bits=None, logit_bits=None, measurements=None):
    """One serial stream. A switch of model requires a fresh KV rebuild.
    The lane teacher is a standalone comparison. callback is full teacher work
    on the candidate side. Each step represents one complete batch-one forward.
    """
    require(isinstance(steps, list) and steps, "no forward trace to price")
    require(isinstance(removed, list) and len(removed) == L, "28 layer widths required")
    require(all(nat(v, "physical FFN removal") < M for v in removed), "empty or invalid FFN")
    require(attention in ("unknown", "dense", "causal"), "attention mode")
    for bits in (weight_bits, activation_bits, kv_bits, logit_bits):
        payload(1, bits)
    saved = 3 * D * sum(removed)
    prev = None
    detail = []
    for j, s in enumerate(steps):
        require(type(s) is dict and set(s) <= FIELDS, "step keys")
        lane, phase = s["lane"], s["phase"]
        require(lane in ("candidate", "teacher", "callback"), "lane")
        require(phase in ("prefill", "append", "rebuild"), "phase")
        require((lane == "teacher") == (steps[0]["lane"] == "teacher"),
                "quote a teacher baseline separately")
        if lane == "teacher":
            require(not saved, "baseline cannot prune")
        p, n, o = (nat(s[f], f) for f in ("prefix", "rows", "logits"))
        P = nat(s.get("padded_prefix", p), "padded_prefix")
        N = nat(s.get("padded_rows", n), "padded_rows")
        cache = s.get("cache", True)
        body = s.get("body_only", False)
        require(type(cache) is bool and type(body) is bool, "cache/body flag")
        require(p <= P and 0 < n <= N and N+P <= LIMIT, "unsupported row count")
        require((body and o == 0) or (not body and 1 <= o <= N),
                "count actual projected logits rows, not logits_to_keep")
        if phase == "prefill":
            require(prev is None and P == 0 and lane != "callback",
                    "one initial prefill per serial context")
        elif phase == "append":
            require(prev is not None and prev == (lane, p, P, True) and p > 0,
                    "missing prefix or reused a different model's keys")
        else:
            require(prev is not None and P == 0 and n >= prev[1],
                    "rebuild must include all prior effective positions")
        prev = lane, p+n, P+N, cache

        kind = s.get("attention", attention)
        require(kind in ("causal", "dense", "unknown"), "attention mode")
        causal = p*n + n*(n+1)//2
        dense = N*(P+N)
        pairs = {"causal": causal, "dense": dense, "unknown": None}[kind]
        cut = saved if lane == "candidate" else 0
        # These are matrix products, not instructions or seconds.
        core = N * (QKVO + FFN - cut) + o*TABLE
        logical = n * (QKVO + FFN - cut) + o*TABLE + PAIR*causal
        shape = None if pairs is None else core + PAIR*pairs
        detail.append(dict(
            index=j, lane=lane, phase=phase, rows=n, padded_rows=N, prefix=p,
            padded_prefix=P, logits=o, attention=kind, cache=cache,
            qkvo_mac=N*QKVO, ffn_mac=N*(FFN-cut), output_mac=o*TABLE,
            causal_pairs=causal, dense_pairs=dense,
            score_mix_mac=None if pairs is None else pairs*PAIR,
            logical_mac=logical, rectangular_mac=core + PAIR*dense,
            scheduled_mac=shape, same_shape_ffn_delta=N*cut,
            rms_coordinates=N*((2*D+Q+K)*L+D), residual_adds=2*L*D*N,
            rope_frequencies=N*(HEAD//2), rotated_coordinates=N*(Q+K)*L,
            silu_and_gate_positions=N*(M*L-cut//(3*D)),
            softmax_rows=N*H*L, dense_score_elements=L*H*dense,
            kv_previous_payload_bytes=payload(P*KV_PER, kv_bits),
            kv_new_payload_bytes=payload(N*KV_PER, kv_bits),
            kv_retained_bytes=payload((P+N)*KV_PER, kv_bits) if cache else 0,
            input_embedding_bytes=payload(N*D, activation_bits),
            logits_payload_bytes=payload(o*V, logit_bits),
        ))

    def add(key, records):
        vals = [rec[key] for rec in records]
        return None if None in vals else sum(vals)

    callbacks = [r for r in detail if r["lane"] == "callback"]
    counters = measured(measurements)
    lanes = {x["lane"] for x in detail}
    model = "teacher" if "teacher" in lanes else "with_callback" if callbacks else "candidate"
    logical_parameters = {k: PARAMS - (saved if k == "candidate" else 0) for k in sorted(lanes)}
    totals = {k: add(k, detail) for k in ("logical_mac", "rectangular_mac",
              "scheduled_mac", "same_shape_ffn_delta", "rows", "padded_rows", "logits")}
    sizes = [r["kv_retained_bytes"] for r in detail]
    totals.update(callback_forwards=len(callbacks),
                  callback_rebuild_rows=sum(r["rows"] for r in callbacks if r["phase"] == "rebuild"),
                  callback_scheduled_mac=add("scheduled_mac", callbacks),
                  callback_logical_mac=add("logical_mac", callbacks),
                  largest_retained_kv_bytes=None if None in sizes else max(sizes))
    return dict(route=model, removed=removed, steps=detail, totals=totals,
                logical_parameters=logical_parameters,
                logical_weight_payload_bytes={k: payload(v, weight_bits) for k, v in logical_parameters.items()},
                widths=dict(weight_bits=weight_bits, kv_bits=kv_bits,
                            activation_bits=activation_bits, logit_bits=logit_bits),
                measurements=counters, total_reduction_established=False)


def compare(baseline, candidate):
    left, right = quote(**baseline), quote(**candidate)
    require(left["route"] == "teacher" and right["route"] != "teacher", "comparison sides")
    a, b = left["totals"], right["totals"]
    delta = None if None in (a["scheduled_mac"], b["scheduled_mac"]) else (
        a["scheduled_mac"] - b["scheduled_mac"])
    # Deliberately no automatic inference of legal equivalence or authentic metering.
    u, v = left["measurements"], right["measurements"]
    complete = not (u["missing"] or v["missing"])
    metrics = None if not complete else {f: u[f]-v[f] for f in ("cpu_ns", *COUNTERS)}
    return dict(baseline=left, candidate=right, scheduled_mac_delta=delta,
                measured_deltas_if_supplied=metrics, total_reduction_established=False)


def example():
    p = dict(lane="teacher", phase="prefill", prefix=0, rows=128, logits=1)
    q = dict(p, lane="candidate")
    fallback = dict(p, lane="callback", phase="rebuild")
    widths = dict(weight_bits=16, kv_bits=16, activation_bits=16, logit_bits=32)
    teacher = dict(steps=[p], removed=[0]*L, attention="causal", **widths)
    pruned = dict(teacher, steps=[q], removed=[1]*L)
    once = compare(teacher, pruned)
    again = compare(teacher, dict(pruned, steps=[q, fallback]))
    head = compare(teacher, dict(pruned, steps=[dict(q, logits=128)]))
    dense = compare(teacher, dict(pruned, attention="dense"))
    require(once["scheduled_mac_delta"] == 128*3*D*L, "prefix count")
    require(all(r["scheduled_mac_delta"] < 0 for r in (again, head, dense)), "missed reversal")
    return {"synthetic_only": True, "original": once["baseline"]["totals"],
            "pruned": once["candidate"]["totals"],
            "with_callback": again["candidate"]["totals"],
            "all_logits_delta": head["scheduled_mac_delta"],
            "dense_delta": dense["scheduled_mac_delta"], "total_reduction_established": False}


if __name__ == "__main__":
    if sys.argv[1:] == ["--example"]:
        data = example()
    elif not sys.argv[1:]:
        request = json.load(sys.stdin)
        data = compare(**request) if "baseline" in request else quote(**request)
    else:
        raise SystemExit("usage: python3 -IB price.py [--example]")
    print(json.dumps(data, indent=2, sort_keys=True, allow_nan=False))
