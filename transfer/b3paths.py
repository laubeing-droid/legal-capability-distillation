"""Offline audit of B3 digest references only. Never a policy, decoder or tool executor.

The private outputs point to the original one-based event lines and zero-based
assistant steps. No messages, commands, argument values, model tensors or tool
returns are recovered. Do not feed these retrospective indices into extraction.
"""
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import json
import os
from pathlib import Path

PINS = {
    "README.md": "0ebc95efc19be9ee1046725f8d23b673eec475cb0a5d188a5158808d8767b20c",
    "inputs.json": "ffc89a045a592781e879d8adb39d794f74796d05ac383134c1ae462ad51c0d64",
    "records/traces.jsonl": "d34366d349b925e643bd3d3e7ed53bb767cc8665082088b3e7f75c17f540bc22",
    "records/events.jsonl.gz": "c09703edb060de460f3524dea7cc532b23ed700f2040a13d2e824dae5bad34f6",
    "ref/results/counterexample.json": "f9ecfe31cdc82ed1d621bbf3c4b448651d175627e9f54b95a47a9f3585a8c6dc",
}
PROBES = ("read_document", "validate_document")


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def enc(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def counts():
    return Counter(traces=0, source_passed=0, actions=0, calls=0, messages=0,
                   no_calls=0, multi_call_steps=0, calls_without_key_names=0,
                   last_step_with_call=0, intervening_system=0, user_after_calls=0,
                   **dict.fromkeys(PROBES, 0))


def audit(root, dest):
    for name, h in PINS.items():
        require(file_hash(root / name) == h, "input mismatch: " + name)
    source = json.loads((root / "inputs.json").read_bytes())["assets"]["log"]
    example = json.loads((root / "ref/results/counterexample.json").read_bytes())["witness"]
    witness = {(example[k]["line1"], example[k]["step0"]) for k in ("prior", "current")}
    checked = []
    cohort = defaultdict(counts)
    uses = defaultdict(set)
    routes = defaultdict(lambda: defaultdict(list))
    conditions = defaultdict(lambda: defaultdict(list))
    total = counts()
    split_by_task = {}
    excluded = set()
    unique = set()
    seq = 0
    dest.mkdir(mode=0o700, exist_ok=False)
    events = root / "records/events.jsonl.gz"
    with (root / "records/traces.jsonl").open("rb") as meta, gzip.open(events) as stream, \
            (dest / "links.jsonl.gz").open("xb") as raw, \
            gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as links:
        for line, data in enumerate(meta, 1):
            trace = json.loads(data)
            tag, ok, task = trace["cohort"], trace["source_passed"], trace["task_sha"]
            split = tag.removeprefix("excluded_").rsplit("_", 1)[0]
            require(tag.endswith("_pass" if ok else "_fail"), "outcome mismatch")
            require(split_by_task.setdefault(task, split) == split, "cross-split task")
            if tag.startswith("excluded_"):
                excluded.add(task)
            require((task, trace["trace_sha"]) not in unique, "duplicate trace")
            unique.add((task, trace["trace_sha"]))
            start = seq + 1
            msgs = [json.loads(next(stream)) for _ in range(trace["messages"])]
            seq += len(msgs)
            require((line, start, seq) == (trace["line"], trace["events_start"], trace["events_end"]), "offsets")
            prefix = [sha(enc(["b3-observed-v1", task]))]
            indices = []
            for i, row in enumerate(msgs):
                require((row["line"], row["message"]) == (line, i), "message index")
                if row["role"] == "assistant":
                    indices.append(i)
                prefix.append(sha(enc([prefix[-1], row["role"], row["bytes"], row["sha"]])))
            require(len(indices) == trace["steps"] and indices[-1] == len(msgs)-1, "step count")
            stat = Counter(traces=1, source_passed=int(ok), actions=len(indices), messages=len(msgs))
            path = []
            for step, i in enumerate(indices):
                following = indices[step+1] if step+1 < len(indices) else len(msgs)
                row = msgs[i]
                require(row["step"] == step, "step index")
                calls = [(c["tool"], c["keys"], c["params_sha"]) for c in row["calls"]]
                action = sha(enc(calls))
                path.append(action)
                terminal = following == len(msgs)
                observations = msgs[i+1:following]
                stat.update(calls=len(calls), no_calls=int(not calls), multi_call_steps=int(len(calls)>1),
                            calls_without_key_names=sum(not c[1] for c in calls),
                            last_step_with_call=int(terminal and bool(calls)),
                            intervening_system=sum(q["role"] == "system" for q in observations),
                            user_after_calls=int(bool(calls) and any(q["role"] == "user" for q in observations)))
                for tool, _, _ in calls:
                    if tool in PROBES:
                        stat[tool] += 1
                        uses[tag, tool].add(line)
                if (line, step) in witness:
                    require(ok and task == example["task_sha256"] and len(calls) == 1, "witness")
                    require(calls[0][0] == example["tool"], "witness tool")
                    checked.append((prefix[i], calls[0][1], calls[0][2]))
                if ok:
                    conditions[prefix[i]][action].append([line, step])
                # References address the original stream. Intervening user rows
                # could include feedback but are not per-call result labels.
                links.write(enc(dict(trace_line1=line, step0=step, before=prefix[i],
                                     action_event1=start+i, calls_sha=action,
                                     observed_event1=list(range(start+i+1, start+following)),
                                     after=prefix[following], terminal=terminal)) + b"\n")
            routes[task][sha(enc(path))].append(dict(trace_line1=line, cohort=tag, source_passed=ok))
            total.update(stat)
            cohort[tag].update(stat)
        require(next(stream, None) is None, "extra event")
    require(len(checked) == 2 and checked[0][:2] == checked[1][:2] and checked[0][2] != checked[1][2],
            "witness divergence")
    require((total["traces"], seq, total["actions"], total["calls"]) ==
            (1545, 101544, 50318, 64066), "coverage")
    for (tag, tool), lines in uses.items():
        cohort[tag][tool + "_traces"] = len(lines)
    multiple = Counter()
    with (dest / "paths.jsonl").open("xb") as paths:
        for task, variants in sorted(routes.items()):
            n = sum(any(r["source_passed"] for r in runs) for runs in variants.values())
            if n > 1:
                multiple["excluded" if task in excluded else "nonexcluded"] += 1
            paths.write(enc(dict(task_sha=task, split=split_by_task[task], routes=variants)) + b"\n")
    branches = {k: v for k, v in conditions.items() if len(v) > 1}
    (dest / "branches.json").write_bytes(enc(branches) + b"\n")
    summary = dict(
        source=source, pinned_files=PINS, use="authorization for training and redistribution not established; audit only",
        coverage=total, cohorts=cohort, distinct_tasks=len(routes),
        tasks_with_multiple_source_passed_call_sequences=multiple,
        observed_prefixes_with_multiple_source_passed_call_bundles=len(branches),
        witness="Only shared indexed prefix, tool and keys plus unequal parameter digests rechecked. No FP16 states here.",
        definition="Prefix hashes task and all earlier (role, length, content digest). Routes hash ordered per-step (tool, keys, parameter digest) bundles, retaining every run. Empty bundles do not distinguish prose. A matching prefix does not establish identical environment state.",
        missing="No values, original messages, typed per-call returns, environment snapshots or final artifacts. Success is the source flag only.",
        executable_replays_from_records=0,
        private_digests={p.name: file_hash(p) for p in sorted(dest.iterdir())})
    (dest / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2, sort_keys=True) + "\n")
    return summary


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=Path("/workspace/b4-original/B3"))
    p.add_argument("--out", type=Path, default=Path("/workspace/transfer-b3"))
    args = p.parse_args()
    target = args.out.resolve()
    require(not target.is_relative_to(args.root.resolve().parent), "outside archive only")
    require(not any((d / ".git").exists() for d in target.parents if d not in (Path("/workspace"), Path("/tmp"))),
            "output must be outside Git")
    os.umask(0o077)
    report = audit(args.root, target)
    print(json.dumps(report["coverage"], sort_keys=True))
