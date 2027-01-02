"""Build the exact anonymous takeover supplement, audit named theorems and replay kernels."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MANIFEST = json.loads((ROOT / "manifest.json").read_text())
MODULES = MANIFEST["modules"]
GROUPS = MANIFEST["groups"]
LEAN = Path(os.environ["LEAN_BIN"]).resolve()
CHECKER = LEAN.with_name("leanchecker")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PATTERN = re.compile(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|opaque|implemented_by|extern|run_cmd|run_tac)\b")


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(args, work, env):
    res = subprocess.run([str(x) for x in args], cwd=work, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    require(res.returncode == 0, f"{' '.join(map(str,args))}\n{res.stdout}")
    return res.stdout


def check_source(name):
    p = ROOT.parents[1] / MODULES[name]["path"]
    b = p.read_bytes()
    data = b.decode()
    r = MODULES[name]
    require(not p.is_symlink() and sha(b) == r["sha256"], f"source hash: {name}")
    require(not FORBIDDEN.search(data), f"forbidden proof construct: {name}")
    require(re.findall(r"^(?:@\[simp\] )?theorem ([A-Za-z][\w.\']*)", data, re.M) == r["public"], f"public inventory: {name}")
    require(re.findall(r"^private theorem ([A-Za-z][\w.\']*)", data, re.M) == r["private"], f"private inventory: {name}")
    require(len(set(r["public"] + r["private"])) == len(r["public"] + r["private"]), f"duplicate declarations: {name}")
    require(set(r["new_public"]) <= set(r["public"]), f"new inventory: {name}")
    require(data.rstrip().endswith("end " + name), f"namespace end: {name}")


def group(names, work):
    out = []
    env = {**os.environ, "LEAN_PATH": str(work), "PATH": str(LEAN.parent) + os.pathsep + os.environ["PATH"]}
    seen = set()
    for name in names:
        r = MODULES[name]
        source = ROOT.parents[1] / r["path"]
        data = source.read_text()
        imports = re.findall(r"^import ([A-Za-z][\w.]*)\s*$", data, re.M)
        require(imports and all(m == "Std" or m == "Init" or m in seen for m in imports), f"dependency order: {name} {imports}")
        shutil.copyfile(source, work / source.name)
        print("TAKEOVER_COMPILING", name, flush=True)
        diagnostics = run([LEAN, "-j2", "-o", name + ".olean", source.name], work, env)
        require(not diagnostics.strip(), f"unexpected compile diagnostics: {name}\n{diagnostics}")
        # Independently elaborate the same proof source and print the axioms
        # of every theorem, including the private lemmas in its own namespace.
        commands = "".join(f"#print axioms {x}\n" for x in r["public"] + r["private"])
        audit_file = "Audit" + name + ".lean"
        end = "end " + name
        prefix = data.rstrip()[:-len(end)]
        (work / audit_file).write_text(prefix + commands + end + "\n")
        audit = run([LEAN, "-j2", audit_file], work, env)
        lines = re.sub(r",\n\s+", ", ", audit).splitlines()
        expected = [name + "." + x for x in r["public"]] + [f"_private.Audit{name}.0.{name}.{x}" for x in r["private"]]
        require(len(lines) == len(expected), f"audit length: {name}\n{audit}")
        for line, wanted in zip(lines, expected, strict=True):
            m = PATTERN.fullmatch(line)
            require(m and m[1] == wanted and (not m[2] or set(m[2].split(", ")) <= AXIOMS), f"audit mismatch {name}: {line}")
        require(sha((work / source.name).read_bytes()) == r["sha256"], f"changed during check: {name}")
        row = {"module": name, "source_sha256": r["sha256"],
               "public": len(r["public"]), "private": len(r["private"]),
               "new_public": len(r["new_public"]), "audit_sha256": sha(audit.encode())}
        print("TAKEOVER_MODULE_AUDITED", json.dumps(row, sort_keys=True), flush=True)
        out.append(row)
        seen.add(name)
    return out


def main():
    require("version 4.30.0," in subprocess.check_output([LEAN, "--version"], text=True), "wrong Lean version")
    names = [m for g in GROUPS for m in g]
    require(len(names) == len(set(names)) == len(MODULES), "duplicate/missing module")
    require({p.stem for p in ROOT.glob("*.lean")} == {n for n,r in MODULES.items() if r["new_public"]}, "unregistered Lean source")
    for name in names:
        check_source(name)
    # All groups use distinct filenames; the aggregate root imports every
    # unmodified compiled module, so a single fresh replay checks the full
    # closure (including Std) without checking that standard library repeatedly.
    with tempfile.TemporaryDirectory(prefix="takeover-") as work:
        work = Path(work)
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            futures = [pool.submit(group, g, work) for g in GROUPS]
            results = [r for job in futures for r in job.result()]
        env = {**os.environ, "LEAN_PATH": str(work), "PATH": str(LEAN.parent) + os.pathsep + os.environ["PATH"]}
        (work / "TakeoverAll.lean").write_text("".join(f"import {name}\n" for name in names))
        diag = run([LEAN, "-j2", "-o", "TakeoverAll.olean", "TakeoverAll.lean"], work, env)
        require(not diag.strip(), f"aggregate compile diagnostics: {diag}")
        print("TAKEOVER_FRESH_KERNEL", len(names), flush=True)
        proof = run([CHECKER, "--fresh", "-v", "TakeoverAll"], work, env)
        checker_sha = sha(proof.encode())
        print("TAKEOVER_FRESH_OK", checker_sha, flush=True)
    totals = {key: sum(r[key] for r in results) for key in ("public", "private", "new_public")}
    require(totals == MANIFEST["totals"], f"wrong totals: {totals}")
    receipt = {"commit": os.getenv("GITHUB_SHA"), "run": os.getenv("GITHUB_RUN_ID"),
               "lean": MANIFEST["lean"], "modules": results, "totals": totals, "fresh_kernel_sha256": checker_sha,
               "manifest_sha256": sha((ROOT / "manifest.json").read_bytes())}
    Path(os.environ.get("TAKEOVER_RECEIPT", "takeover-receipt.json")).write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print("TAKEOVER_VERIFIED", json.dumps(totals, sort_keys=True), receipt["commit"], flush=True)


if __name__ == "__main__":
    main()
