"""Cross-check live or archived Lean 4.30.0 compiler output, annotations, and declarations."""
import hashlib
import json
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BASELINE_COUNT = 637
BASELINE_SHA256 = "2e1da480d7f3bae44c5a9324ced001938abe81eca45aa3b741f4b38c9e0e1abb"


def read_lf(path: Path) -> str:
    return path.read_text(encoding="utf-8").replace("\r\n", "\n")


def parse_names(body: str) -> list[str]:
    return re.findall(r"^'([^']+)'", body, re.M)


def verify_axioms_and_order(body: str, old: str, base: Path) -> tuple[list[str], list[str], set[str]]:
    assert hashlib.sha256(old.encode("utf-8")).hexdigest() == BASELINE_SHA256, (
        "Baseline transfer_equivalence/ci-axioms.txt SHA-256 mismatch"
    )
    assert body.startswith(old), "New axiom output must literally preserve all 637 baseline declarations as prefix"

    mods = re.search(r"^modules=\((.*)\)$", read_lf(base / "check.sh"), re.M)[1].split()
    expected = parse_names(old)
    assert len(expected) == BASELINE_COUNT
    assert {p.stem for p in base.glob("*.lean")} == set(mods), (
        f".lean files in {base} do not match check.sh modules={mods}"
    )

    for module in mods:
        source = read_lf(base / f"{module}.lean")
        mod_thms = [f"{module}.{n}" for n in re.findall(r"^theorem (\w+)", source, re.M)]
        assert mod_thms, f"Module {module}.lean declares zero top-level theorems"
        expected += mod_thms

    actual = parse_names(body)
    assert actual == expected, f"Declaration order/name mismatch: first diff near {len(actual)} vs {len(expected)}"
    assert len(expected) == len(set(expected)), "Duplicate theorem declaration name detected"
    assert actual[-1].startswith("Closure19."), f"Final audited declaration must belong to Closure19, got {actual[-1]}"

    deps: set[str] = set()
    for line in re.sub(r",\n\s+", ", ", body).splitlines():
        parsed = re.fullmatch(
            r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",
            line,
        )
        assert parsed, f"Malformed #print axioms output line: {line!r}"
        if parsed[1]:
            deps.update(parsed[1].split(", "))
    assert deps <= ALLOWED_AXIOMS, f"Disallowed axioms detected: {deps - ALLOWED_AXIOMS}"
    return mods, expected, deps


def extract_live_body(raw_log: str, old: str) -> tuple[str, str]:
    assert "Lean (version 4.30.0," in raw_log, "Missing official Lean 4.30.0 banner in compiler log"
    assert "sorryAx" not in raw_log, "Forbidden sorryAx detected in compiler log"
    untimed = re.sub(r"^\d{4}-\d\d-\d\dT\S+Z ", "", raw_log, flags=re.M)
    assert not re.search(r"^[\w/.-]+\.lean:\d+:\d+: (error|warning):", untimed, re.M), (
        "Compiler error or warning detected in Lean log"
    )
    pre_notice = re.split(r"^(?:##\[notice\]|::notice )", untimed, maxsplit=1, flags=re.M)[0]
    pre_notice = re.sub(r"Checked \d+ declarations\.\n\Z", "", pre_notice)
    idx = pre_notice.find(old)
    assert idx != -1, "Baseline 637-declaration ci-axioms.txt prefix not found in live compiler log"
    body = pre_notice[idx:]
    return untimed, body


def main() -> None:
    base = Path(__file__).resolve().parent
    old_candidates = [
        base.parent / "transfer_equivalence" / "ci-axioms.txt",
        base.parent.parent / "legal-capability-distillation" / "research" / "transfer_equivalence" / "ci-axioms.txt",
    ]
    old_path = next((p for p in old_candidates if p.is_file()), None)
    assert old_path is not None, "Cannot locate transfer_equivalence/ci-axioms.txt"
    old = read_lf(old_path)

    if len(sys.argv) >= 3 and sys.argv[1] == "--live":
        raw = read_lf(Path(sys.argv[2]))
        untimed, body = extract_live_body(raw, old)
        mods, expected, deps = verify_axioms_and_order(body, old, base)
        assert untimed.endswith(f"Checked {len(expected)} declarations.\n"), (
            f"Log must end with 'Checked {len(expected)} declarations.'"
        )
        print("LIVE_AUDIT_OK", len(mods), len(expected), len(expected) - BASELINE_COUNT, sorted(deps))
        print(hashlib.sha256(body.encode("utf-8")).hexdigest())
        return

    meta = json.loads(read_lf(base / "ci-job.json"))
    assert meta["conclusion"] == "success" and meta["name"] == "unified"
    assert all(step["conclusion"] == "success" for step in meta["steps"])
    parts = json.loads(read_lf(base / "ci-annotations.json"))
    assert [p["title"] for p in parts] == [f"Unified audit {i:02d}" for i in range(len(parts))]
    prefix = "".join(p["message"] + "\n" for p in parts)
    body = read_lf(base / "ci-axioms.txt")
    assert prefix and body.startswith(prefix)
    mods, expected, deps = verify_axioms_and_order(body, old, base)

    raw = read_lf(base / "ci-lean.log")
    untimed, extracted_body = extract_live_body(raw, old)
    assert extracted_body == body
    last_decl = expected[-1]
    assert body in untimed.replace("##[notice]", "").split(f"'{last_decl}'", 1)[1]
    assert untimed.replace("##[notice]", "").count(body) == 2
    assert untimed.endswith(f"Checked {len(expected)} declarations.\n")
    print(meta["head_sha"], meta["run_id"], meta["id"])
    print(len(mods), len(expected), len(expected) - BASELINE_COUNT, sorted(deps))
    print(hashlib.sha256(body.encode("utf-8")).hexdigest())


if __name__ == "__main__":
    main()
