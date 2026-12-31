"""Compile a new suffix in a clean directory containing an authenticated prefix.

Use the original shell checks and cumulative audits. Only the identical per-module
loop is parallelized. The workflow runs each original fresh replay separately.
"""

import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
IDENT = r"[A-Za-z][A-Za-z0-9_]*"
LOOP = '''for m in "${mods[@]}"; do
  cp "$src/STAGE/$m.lean" .
  echo "Checking $m"
  "$LEAN_BIN" -j2 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.out"
  test ! -s "$m.out"
done
'''
RULE = r"""
SHELL := /bin/bash
.SHELLFLAGS := -euo pipefail -c
%.olean: %.lean
	@echo "Checking $*"
	@"$$LEAN_BIN" -j2 -o "$@" "$<" 2>&1 | tee "$*.out"
	@test ! -s "$*.out"
"""


def require(ok, where):
    if not ok:
        raise SystemExit(f"Invalid proof build input: {where}")


def split_script(name):
    path = ROOT / (name + ".sh")
    source = "g20" if name == "joined" else name
    require(not path.is_symlink(), path)
    text = path.read_bytes().decode()
    # The script and its directory are trusted checkout inputs, never cache data.
    loop = LOOP.replace("STAGE", source)
    require(text.count(loop) == 1, path)
    pre, tail = text.split(loop)
    mods = re.search(rf"^mods=\(({IDENT}(?: {IDENT})*)\)\ncd {source}$", pre, re.M)
    end = re.search(r"\nleanchecker --fresh -v (\w+)\necho '(A_[A-Z0-9_]+)_FRESH_OK'\n\Z", tail)
    require(mods and end and text.count("leanchecker") == text.count("_FRESH_OK") == 1, path)
    review, marker = end.groups()
    audit = tail[:end.start() + 1]
    old = re.search(r'^old=Path\("([A-Za-z0-9_]+)\.out"\)\.read_bytes\(\)$', audit, re.M)
    require(old and f"  grep '^#print axioms ' {old[1]}.lean\n" in audit
            and 'print "#print axioms " m "." $2' in audit
            and f'"$LEAN_BIN" -j2 -o {review}.olean {review}.lean > {review}.out ' in audit,
            path)
    require(pre.endswith('for m in "${mods[@]}" ' + review + '; do\n'
                         '  test ! -e "$m.olean" && test ! -e "$m.lean" || exit 1\ndone\n')
            and 'set -euo pipefail\n' in pre and 'sha256sum -c SHA256SUMS\n' in pre
            and 'if grep -nE ' in pre and audit.startswith('{\n')
            and f'}} > {review}.lean\n' in audit and 'assert raw.startswith(old)' in audit
            and f'print("{marker}_AUDIT",' in audit
            and re.search(rf"\nPY\necho '[0-9a-f]{{64}}  {review}\.out' \| sha256sum -c\n\Z", audit),
            path)
    modules = mods[1].split()
    setup = 'set -euo pipefail\numask 077\nmods=(' + mods[1] + ')\n'
    return source, modules, old[1], review, pre, setup + audit


def files(source, modules):
    folder = ROOT / source
    manifest = folder / "SHA256SUMS"
    require(not folder.is_symlink() and not manifest.is_symlink(), folder)
    paths = [folder / (m + ".lean") for m in modules]
    require(set(folder.rglob("*.lean")) == set(paths), folder)
    for path in paths:
        require(path.is_file() and not path.is_symlink(), path)
    # Bind the exact bytes copied below, even if a file changes after preflight.
    data = {m: f.read_bytes() for m, f in zip(modules, paths)}
    sums = [f"{hashlib.sha256(b).hexdigest()}  {m}.lean" for m, b in data.items()]
    require(sorted(sums) == sorted(manifest.read_text().splitlines()), manifest)
    return data


def build(out, suffix):
    stages = (ROOT / "ci/stages").read_text().splitlines()
    require(out.is_absolute() and out.is_dir() and not out.is_symlink(), out)
    require(suffix and suffix == stages[-len(suffix):] and
            all(re.fullmatch("[a-z][a-z0-9_]*", s) for s in suffix), suffix)
    os.umask(0o077)
    for key in ("MAKEFLAGS", "GNUMAKEFLAGS", "MAKEFILES", "BASH_ENV",
                "LEAN_PATH", "PYTHONPATH", "PYTHONOPTIMIZE"):
        os.environ.pop(key, None)
    env = dict(os.environ, LEAN_PATH=str(out))
    audits, names, sources = [], set(), {}
    last = None
    for name in suffix:
        source, modules, previous, review, pre, audit = split_script(name)
        if last is None:
            for ext in (".lean", ".out"):
                f = out / (previous + ext)
                require(f.is_file() and not f.is_symlink(), f)
        else:
            require(previous == last, name)
        last = review
        for m in [*modules, review]:
            require(m not in names and not any(out.glob(m + ".*")), m)
            names.add(m)
        subprocess.run(["bash", "-c", pre, ROOT / (name + ".sh"), out], check=True)
        sources.update(files(source, modules))
        audits.append((name, audit))

    # Original order is topological. An import must refer to an earlier source,
    # to the verified prefix, or to Lean's built-in Init.
    rules = ["all: " + " ".join(m + ".olean" for m in sources), RULE]
    seen = set()
    for m, data in sources.items():
        deps = []
        for line in data.decode().splitlines():
            if re.match(r"^\s*(?:public\s+)?import\b", line):
                require(re.fullmatch("import " + IDENT, line), line)
                dep = line.split()[1]
                if dep in seen:
                    deps.append(dep + ".olean")
                elif dep != "Init":
                    # Never expose old objects to make's timestamp-based rebuilds.
                    f = out / (dep + ".olean")
                    require(f.is_file() and not f.is_symlink(), f)
        rules.append(f"{m}.olean: " + " ".join(deps))
        seen.add(m)
        with (out / (m + ".lean")).open("xb") as f:
            f.write(data)
    subprocess.run(["make", "-rR", "-j2", "--output-sync=target", "-f", "-", "all"],
                   cwd=out, env=env, input="\n".join(rules) + "\n", text=True, check=True)
    for name, audit in audits:
        print("Auditing", name, flush=True)
        subprocess.run(["bash", "-c", audit], cwd=out, env=env, check=True)


if __name__ == "__main__":
    build(Path(sys.argv[1]), sys.argv[2:])
