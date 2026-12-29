"""Offline, inert index of the B2 validation panel. Never invoke recorded tools.

python3 -B transfer/b2paths.py /workspace/b4-original /workspace/transfer-b2

Both JSONL files are private evaluation material. A state is only the byte
prefix of an original transcript. A batch of calls has one common before and
after state. Matching paths and previews establish co-occurrence, not causation.
"""
import argparse
import csv
import hashlib
import io
import json
import os
import re
import zipfile
from collections import Counter, defaultdict
from pathlib import Path, PurePosixPath

MANIFEST = "7b942f0f5e32b1790642d60b043f64663c526893ecb42832782f4d5f9dec368a"
PANEL = "run_16x8_v12"
NOTICES = ("Ivo-MIT.txt", "Harvey-MIT.txt", "dataset-card.md")


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(obj):
    return json.dumps(obj, ensure_ascii=True, sort_keys=True, allow_nan=False,
                      separators=(",", ":")).encode() + b"\n"


class Original:
    def __init__(self, root):
        self.root = root.resolve()
        raw = (self.root / "SHA256SUMS").read_bytes()
        require(sha(raw) == MANIFEST, "Unexpected original SHA256SUMS")
        self.sums = {}
        for line in raw.decode().splitlines():
            digest, name = line.split("  ", 1)
            if name.startswith("B2/") or name == "assets.tsv":
                self.sums[name] = digest
        self.objects = set()

    def read(self, name):
        path = self.root / name
        require(path.resolve().is_relative_to(self.root), "Non-local source")
        raw = path.read_bytes()
        require(sha(raw) == self.sums[name], "Source checksum mismatch")
        return raw

    def record(self, name):
        return self.read("B2/records/" + name)

    def payloads(self, episode):
        blobs = {}
        for key, item in episode["files"].items():
            digest = item["sha256"]
            require(re.fullmatch("[0-9a-f]{64}", digest), "Invalid record digest")
            blob = self.record("objects/" + digest + ".record")
            require(sha(blob) == digest and len(blob) == item["bytes"], "Bad object")
            blobs[key] = blob
            self.objects.add(digest)
        return blobs


def evidence(blobs):
    docs = {}
    for name, blob in blobs.items():
        if not name.startswith("output/"):
            continue
        item = dict(sha256=sha(blob), bytes=len(blob))
        if name.endswith(".docx"):
            with zipfile.ZipFile(io.BytesIO(blob)) as archive:
                item["basic_docx_check"] = (archive.testzip() is None
                                            and "word/document.xml" in archive.namelist())
        docs[name] = item
    return docs


def state(prefix, lines):
    return dict(through_line=lines, prefix_sha256=prefix.hexdigest())


def extract(blob, outputs, counts):
    """Use the source's order and unique (turn,tool,raw arguments) join."""
    lines = blob.splitlines(keepends=True)
    p, turns = 0, []
    prefix = hashlib.sha256()
    listing, read_names = defaultdict(list), set()
    flags, used = set(), set()
    prior_shell_error = None
    while p < len(lines):
        first = p + 1
        a = json.loads(lines[p])
        turn = a["turn"]
        require(a["role"] == "assistant" and turn == len(turns) + 1, "Bad turn")
        before = state(prefix, p)
        prefix.update(lines[p])
        p += 1
        batch, seen = [], set()
        actions = a["tool_calls"] or []
        counts["assistant_turns"] += 1
        counts["batched_turns"] += int(len(actions) > 1)
        for i, call in enumerate(actions):
            name, raw = call["name"], call["arguments"]
            key = (turn, name, raw)
            r = json.loads(lines[p])
            require(r["role"] == "tool" and key not in seen and
                    key == (r["turn"], r["tool_name"], r["arguments"]), "Ambiguous join")
            seen.add(key)
            used.add(name)
            args = json.loads(raw)
            require(isinstance(args, dict), "Unparsed argument")
            preview = r["result_preview"]
            prefix.update(lines[p])
            p += 1
            counts["calls_matched"] += 1
            counts["empty_preview"] += int(preview == "")
            counts["preview_1000_chars"] += int(len(preview) == 1000)
            item = dict(slot=i, tool=name, arguments_raw=raw, arguments=args,
                        receipt_line=p, result_preview=preview, full_result=None,
                        receipt_line_sha256=sha(lines[p-1]))
            if name == "glob":
                for line in preview.splitlines():
                    listing[line].append((turn, p))
            elif name == "read":
                path = args["file_path"]
                base = PurePosixPath(path).name
                refs = [line for earlier, line in listing[base] if earlier < turn]
                item["earlier_glob_lines_matching_basename"] = refs
                if refs and preview and not preview.startswith("Error"):
                    flags.add("listed_read")
                    read_names.add(base)
                    flags.add("listed_read_bare" if path == base else "listed_read_prefixed")
            elif name == "write":
                path, content = args["file_path"], args["content"]
                data = content.encode()
                key_out = "output/" + path
                same = outputs.get(key_out, {}).get("sha256") == sha(data)
                item["content_sha256"] = sha(data)
                item["same_path_output_exact_bytes"] = same
                ack = re.fullmatch(r"Wrote (\d+) bytes to (.*)", preview)
                if ack and ack[2] == path:
                    reported = int(ack[1])
                    item["lengths"] = dict(reported_bytes=reported, utf8_bytes=len(data),
                                           characters=len(content))
                    counts["write_ack_path"] += 1
                    counts["ack_equals_characters"] += int(reported == len(content))
                    counts["ack_equals_utf8_bytes"] += int(reported == len(data))
                    if same:
                        flags.add("write_ack_and_artifact")
                        counts["write_ack_and_artifact_calls"] += 1
                elif preview.startswith("Error"):
                    counts["write_explicit_error"] += 1
            elif name == "bash":
                if prior_shell_error is not None and prior_shell_error < turn:
                    flags.add("later_shell_after_error_marker")
                    item["earlier_shell_error_marker_turn"] = prior_shell_error
                if re.search(r"No such file or directory|FileNotFoundError|Traceback \(most recent call last\)", preview):
                    prior_shell_error = turn
                    flags.add("shell_error_marker")
            batch.append(item)
        turns.append(dict(turn=turn, before=before, assistant_line=first,
                          text_available=a["text"] is not None, actions=batch,
                          after=state(prefix, p)))
    require(prefix.hexdigest() == sha(blob), "Incomplete prefix index")
    if len(read_names) >= 2:
        flags.add("multiple_listed_reads")
    return turns, flags, used


def summarize_group(rows):
    succeeded = sum(rows)
    return dict(tasks=len(rows), strict_pass=succeeded, failed=len(rows)-succeeded)


def main(root, out):
    os.umask(0o077)
    out = out.resolve()
    require(not any(out.is_relative_to(x) for x in
                    (root.resolve(), Path(__file__).resolve().parents[1])),
            "Keep evaluation files apart from source and code")
    src = Original(root)
    notices = {name: src.record(name) for name in NOTICES}
    inputs = json.loads(src.read("B2/inputs.json"))
    assets = list(csv.DictReader(io.StringIO(src.read("assets.tsv").decode()), delimiter="\t"))
    permissions = {}
    for k in ("ivo", "base"):
        pin = inputs[k]
        rows = [r for r in assets if r["stages"] == "B2" and r["repo"] == pin["repo"]
                and r["version"] == pin["rev"] and r["scope"] == "header"]
        require(rows and all(r["permission"].lower() == "mit" for r in rows), "License mismatch")
        permissions[k] = dict(repo=pin["repo"], rev=pin["rev"], manifest_permission="MIT")
    art = inputs["art"]
    table_name, split_name = "metrics/validation/tasks.csv", "splits/validation.csv"
    tables = []
    for name in (table_name, split_name):
        raw = src.record(name)
        require(sha(raw) == art["files"][name], "Unpinned panel")
        tables.append(list(csv.DictReader(io.StringIO(raw.decode()))))
    all_metrics, split = tables
    step = [r for r in all_metrics if r["step"] == "65"]
    panel = {r["task_id"]: r for r in step}
    episodes = [json.loads(line) for line in src.record("episodes.jsonl").splitlines()]
    require(len(episodes) == len(step) == len(panel) == len(split) == 180 and
            set(panel) == {r["task_id"] for r in split} == {r["id"] for r in episodes},
            "Incomplete or duplicated panel")
    # Prior validation checkpoints are metadata only. They supply no additional traces.
    repeats = defaultdict(list)
    for row in all_metrics:
        if (0 < int(row["step"]) <= 65 and row["ending"] == "ok"
                and all(row[f"all_pass_{n}"] == "True" for n in range(1, 4))):
            repeats[row["task_id"]].append(int(row["step"]))
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    for name, raw in notices.items():
        (out / name).write_bytes(raw)
    counts, models, endings = Counter(), Counter(), Counter()
    successful_tools, successful_actions = set(), set()
    stats, patterns = defaultdict(list), defaultdict(list)
    result_name = "outcomes.jsonl"
    with (out / "paths.jsonl").open("xb") as paths, (out / result_name).open("xb") as results:
        for index, episode in enumerate(episodes, 1):
            k = episode["id"]
            ref = panel[k]
            require(ref["run"] == PANEL and ref["stage"] == "eval_round_005" and
                    f"/{PANEL}/episodes/eval_round_005/" in episode["directory"], "Wrong run")
            files = src.payloads(episode)
            docs = evidence(files)
            trace = files["transcript.jsonl"]
            tr = sha(trace)
            turns, flags, used = extract(trace, docs, counts)
            require(sum(len(t["actions"]) for t in turns) == episode["n"], "Lost actions")
            metrics = json.loads(files["metrics.json"])
            outcome = json.loads(files["outcome.json"])
            judges = []
            for n in range(1, 4):
                judge = json.loads(files[f"judge_{n}.json"])
                require(judge["task_id"] == k and
                        judge["all_pass"] == (judge["n_passed"] == judge["n_criteria"]) and
                        str(judge["all_pass"]) == ref[f"all_pass_{n}"], "Judge mismatch")
                judges.append({key: judge[key] for key in ("n_passed", "n_criteria", "all_pass")})
            require(metrics["task"] == k, "Task mismatch")
            for field in ("task_id", "reward", "ending", "turns", "sampled_tokens",
                          "all_pass", "deliverable_tokens", "rollout"):
                value = outcome[field]
                require(("" if value is None else str(value)) == ref[field], "Metric mismatch")
            ok = outcome["ending"] == "ok" and all(j["all_pass"] for j in judges)
            require(ok == episode["strict_pass"], "Strict outcome mismatch")
            action_path = [[(a["tool"], a["arguments_raw"]) for a in t["actions"]] for t in turns]
            route = sha(encode(action_path))
            if ok:
                successful_actions.add(route)
                successful_tools.add(sha(encode([[a[0] for a in group] for group in action_path])))
            if any(x.get("basic_docx_check") for x in docs.values()):
                flags.add("basic_docx_check")
            for group in ["all", "lane/" + ref["lane"], *flags, *("tool/" + n for n in used)]:
                stats[group].append(ok)
            # Never allow a same-batch action to count as a response to its neighbour.
            for t in turns:
                for action in t["actions"]:
                    tool = action["tool"]
                    counts["calls/" + tool] += 1
                    if ok:
                        counts["calls_in_strict_pass/" + tool] += 1
                counts["strict_pass_turns"] += int(ok)
            per_task = set()
            for prior, later in zip(turns, turns[1:]):
                for a in prior["actions"]:
                    preview = a["result_preview"]
                    status = "empty" if not preview else "Error_prefix" if preview.startswith("Error") else "other"
                    following = [x["tool"] for x in later["actions"]] or ["no_call"]
                    for tool in following:
                        per_task.add("/".join((a["tool"], status, tool)))
            for relation in per_task:
                patterns[relation].append(ok)
            models[metrics["model"]] += 1
            endings[outcome["ending"]] += 1
            counts["file_references"] += len(files)
            counts["missing_reported_turns"] += outcome["turns"] - len(turns)
            ends_on_receipt = bool(turns[-1]["actions"])
            counts["ends_on_tool_receipt"] += ends_on_receipt
            counts["no_terminal_assistant_text"] += ends_on_receipt or not turns[-1]["text_available"]
            counts["artifact_count"] += len(docs)
            counts["docx_basic_ok"] += sum(bool(x.get("basic_docx_check")) for x in docs.values())
            counts["repeat_other_checkpoint_strict_pass"] += ok and len(set(repeats[k])) > 1
            paths.write(encode(dict(index=index, task_id=k, transcript_sha256=tr,
                                    action_path_sha256=route,
                                    source_episode_line=index, initial_prompt=None,
                                    environment=None, turns=turns, outcome_line=index)))
            results.write(encode(dict(index=index, transcript_sha256=tr, task_id=k,
                                      strict_pass=ok, outcome=outcome, judges=judges,
                                      matching_validation_steps=sorted(repeats[k]),
                                      source_files=episode["files"], artifacts=docs,
                                      last_assistant_line=turns[-1]["assistant_line"],
                                      ends_on_tool_receipt=ends_on_receipt,
                                      reported_minus_present_turns=outcome["turns"] - len(turns),
                                      flags=sorted(flags), model=metrics["model"])))
    counts["objects_verified"] = len(src.objects)
    summary = dict(
        source_manifest=MANIFEST, source_episode_sha256=src.sums["B2/records/episodes.jsonl"],
        source_pin_sha256=src.sums["B2/inputs.json"], generator_sha256=sha(Path(__file__).read_bytes()),
        dataset=dict(repo=art["repo"], rev=art["rev"], split="validation", step=65,
                     run=PANEL, archive_sha256_from_manifest=art["files"][f"archives/train/{PANEL}.tar.zst"],
                     permission="Ivo MIT + Harvey LAB MIT per card. Harvey notice reconstructed in archive."),
        scope="retrospective evaluation only, no training or execution",
        local_weight_pins=permissions, metrics_model_labels=models,
        episode_bound_weight_hash=None, full_states_available=False, full_receipts_available=False,
        identical_task_multiple_observed_paths=0, distinct_tasks=len(panel),
        across_strict_pass_tasks_unique_batched_tool_sequences=len(successful_tools),
        across_strict_pass_tasks_unique_batched_action_sequences=len(successful_actions),
        tasks_strict_at_multiple_steps_5_to_65=sum(len(set(v)) > 1 for v in repeats.values()),
        endings=endings, counts=counts,
        groups={k: summarize_group(v) for k, v in stats.items()},
        next_batch_task_counts={k: summarize_group(v) for k, v in patterns.items()},
        private_sha256={name: sha((out / name).read_bytes())
                        for name in ("paths.jsonl", result_name, *NOTICES)})
    (out / "summary.json").write_text(json.dumps(summary, sort_keys=True, indent=2) + "\n")
    print(json.dumps(dict(counts=counts, groups=summary["groups"],
                          summary_sha256=sha((out / "summary.json").read_bytes())), sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.root, args.out)
