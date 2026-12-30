"""Read only pinned, redacted receipts. Never import or run old executors."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PINS = {
    "transfer/results/act/receipts.jsonl": "4e484747207b9c45f059920d429e4d3b16da5bc5839ae14b1f5542a3a9f91f12",
    "transfer/results/act/replay.json": "e36dd6fa3bd046b41cb228ecb09f79064589bf77f4627041ffb1704ba45b6412",
    "research/receipts/04/G/attempts.jsonl": "d5e1094db30d3f4b940e484a17901f168697dc154aecfc313cb7f489187d17cc",
    "research/receipts/06/P/attempts.jsonl": "48a466c82e0f8156d37923177694d1e0acb73473d79d53fc6555bde2e66a1f6d",
    "research/receipts/07/ranges.json": "4d7bd2ac67d4f5c17284c6296160dd6164732f8de2214b8c09fd735fba821df9",
    "research/receipts/07/rebound.json": "149c6f4dbd7f2817d2126c626d388ce1ea75ed4a4f2397ff302fabaf6678adc2",
    "research/receipts/08/check.json": "f972d612ce80c8afdc38d4963e9575ddad0a554b2927722d17692420482dd7fb",
}
PDF_SHA = "ca57d778725a918472cc5f1a5b9b7f86ab8ed829401ace44388a14ea58d05e56"


def require(test):
    if not test:
        raise ValueError("frozen receipt mismatch")


def read(path):
    data = (ROOT / path).read_bytes()
    require(sha256(data).hexdigest() == PINS[path])
    if path.endswith(".jsonl"):
        return [json.loads(line) for line in data.splitlines()]
    return json.loads(data)


def digest(value):
    encoded = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return sha256(encoded.encode()).hexdigest()


def archived_actions():
    records = read("transfer/results/act/receipts.jsonl")
    replay = read("transfer/results/act/replay.json")
    modes = ("before", "after", "case_no_layer_before")
    passed = {}
    for mode in modes:
        rows = sorted((r for r in records if r["mode"] == mode), key=lambda r: r["case"])
        require([r["case"] for r in rows] == list(range(10)))
        require([r["verdict"] for r in rows] == replay[mode]["verdicts"])
        wins = [r for r in rows if r["verdict"] == "pass"]
        require(all(r["artifact"] and r["steps"][-1]["op"] == "save_draft" for r in wins))
        passed[mode] = {r["case"] for r in wins}
    return dict(goals=10, passed={k: len(v) for k, v in passed.items()},
                lost_after=len(passed["before"] - passed["after"]),
                gained_after=len(passed["after"] - passed["before"]))


def events(row):
    return [(s["op"], s["args"], s["receipt"], s["parents"]) for s in row["steps"]]


def evidence_graph(row):
    """Compare dependencies up to event renumbering before the first check."""
    steps = events(row)
    stop = next(i for i, s in enumerate(steps) if s[0] == "check")
    labels = [s[:3] for s in steps[:stop]]
    require(len(set(labels)) == stop)  # Unique labels make graph comparison exact here.
    return frozenset((labels[i], frozenset(labels[p] for p in steps[i][3]))
                     for i in range(stop))


def joint():
    rows = read("research/receipts/06/P/attempts.jsonl")
    by_goal = {}
    for r in rows:
        group = by_goal.setdefault(r["goal_sha"], {})
        require(r["mode"] not in group)
        group[r["mode"]] = r
        require(len(r["steps"]) <= 18)
        for i, s in enumerate(r["steps"]):
            require(all(0 <= j < i for j in s["parents"]))
    require(len(by_goal) == 12 and all(len(g) == 11 for g in by_goal.values()))
    by_mode = Counter({m: 0 for m in next(iter(by_goal.values()))})
    path_counts, graph_counts, shared_prefix = Counter(), Counter(), Counter()
    accepted = 0
    for group in by_goal.values():
        require(set(group) == set(by_mode))
        wins = [r for r in group.values() if r["verdict"] == "pass"]
        by_mode.update(r["mode"] for r in wins)
        if not wins:
            continue
        accepted += 1
        main = group["compiled"]
        require(main["verdict"] == group["chars"]["verdict"] == "pass")
        require(main["artifact"] and main["docx_sha"])
        require(len({(r["artifact"], r["docx_sha"]) for r in wins}) == 1)
        path_counts[len({tuple(s["op"] for s in r["steps"]) for r in wins})] += 1
        graphs = {r["mode"]: evidence_graph(r) for r in wins}
        graph_counts[len(set(graphs.values()))] += 1
        require({m for m, graph in graphs.items() if graph != graphs["compiled"]} == {"alternative"})
        require("date" in {tag[0] for tag, _ in graphs["compiled"]})
        require("difference" in {tag[0] for tag, _ in graphs["alternative"]})
        for mode, status, flag in [
            ("no_search_retry", "search_failed", "no_unique_leader_for_topic"),
            ("no_projection", "projection_disabled", "unsupported_or_alias"),
        ]:
            stopped = group[mode]
            if stopped["verdict"] == "pass":
                continue
            prefix = events(stopped)
            require(stopped["status"] == status and stopped["verdict"] == "stop")
            require(prefix == events(main)[:len(prefix)] and len(prefix) < len(main["steps"]))
            require([len(prefix) - 1, flag] in stopped["flags"] and [len(prefix) - 1, flag] in main["flags"])
            shared_prefix[status] += 1
    old = read("research/receipts/08/check.json")["summary"]["P"]
    require(old["all_outcomes_equal"] == len(by_goal) and old["docx_matches"] == by_mode["compiled"])
    return dict(attempts=len(rows), goals=len(by_goal), accepted_goals=accepted,
                passes=by_mode, same_product_and_docx_goals_by_op_sequence_count=path_counts,
                goals_by_distinct_precheck_graph_count=graph_counts,
                stops_with_same_prefix_on_accepted_goals=shared_prefix)


def cut(outputs, side):
    """Exact empirical symbol error, free lookup table, side known to both ends."""
    cells = {}
    for y, s in zip(outputs, side, strict=True):
        cells.setdefault(s, Counter())[y] += 1
    codes = max(len(counts) for counts in cells.values())
    bits = (codes - 1).bit_length()
    errors = [len(outputs) - sum(n for counts in cells.values()
                                 for _, n in counts.most_common(2**b)) for b in range(bits + 1)]
    return dict(codes_for_zero_error=codes, fixed_bits=bits, min_mistakes_by_bits_from_zero=errors)


def changed_receipt():
    frozen = read("research/receipts/04/G/attempts.jsonl")
    initial = {r["goal_sha"]: r for r in frozen if r["mode"] == "compiled"}
    old = read("research/receipts/07/ranges.json")
    new = read("research/receipts/07/rebound.json")
    require(len(initial) == len(new) == len({r["goal"] for r in new}) == 9)
    require(len({r["source"] for r in new}) == len(new))
    chain = ["references", "references", "ordinal", "pdf", "verify"]
    params, sources = [], []
    blocked = 0
    for a, b in zip(old, new, strict=True):
        require(all(a[k] == b[k] for k in ("goal", "source", "start", "first")))
        require(a["old_proof_blocked"] and b["old_proof_blocked"] and b["transitive_tamper_blocked"])
        require(a["source_retained"] and b["source_retained"])
        require(b["actions"] == ["read", *chain, "range", *chain])
        receipts = b["receipts"]
        require(len(receipts) == 12 and receipts[1] != receipts[7])
        # Match the original full-document read through verify and recompute PDF args.
        orig = initial[b["goal"]]
        require(orig["verdict"] == "pass")
        steps = orig["steps"]
        require([s["op"] for s in steps[1:7]] == b["actions"][:6])
        require([s["receipt"] for s in steps[1:7]] == receipts[:6])
        require(steps[4]["parents"] == [3] and steps[5]["parents"] == [4])
        require(steps[5]["args"] == digest(["pdf", {"index": b["first"], "pdf_sha": PDF_SHA}]))
        for i, y in [(3, b["first"]), (9, b["second"])]:
            require(type(y) is int and y > 0 and digest(y) == receipts[i])
            params.append(y)
            sources.append((b["goal"], b["source"]))
        if a["second"] == "unchanged_repeat":
            blocked += 1
            require(a["actions"] == b["actions"][:8] and a["receipts"] == receipts[:8])
            require(b["first"] == b["second"] and receipts[2:6] == receipts[8:12])
            require(b["rechecks"] == [[i, i - 6] for i in range(8, 12)])
        else:
            require(a["actions"] == b["actions"] and a["receipts"] == receipts)
            require(a["second"] == b["second"] != b["first"] and not b["rechecks"])
    return dict(pairs=len(new), changed_parameter=len(new) - blocked,
                duplicate_block_then_revalidated=blocked, linked_original_pdf_calls=len(initial),
                ordinal_receipt_checks=len(params), no_side=cut(params, [None] * len(params)),
                goal_source_side=cut(params, sources), ordinal_side=cut(params, params))


if __name__ == "__main__":
    print(json.dumps(dict(sha256=PINS, B4=archived_actions(), P=joint(), G=changed_receipt()),
                     sort_keys=True, indent=2))
