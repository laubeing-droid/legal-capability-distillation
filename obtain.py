"""Default mode freezes metadata only. Select --read G or H after protocol freeze."""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path
from urllib.parse import quote

REMOTE = "https://github.com/LawRefBook/Laws"
REV = "8d57497a5ccc2961de01be76bde61f8a34dd3589"
FAMILIES = ("侵权责任编", "合同编", "婚姻家庭编", "总则编", "时间效力", "担保制度", "物权编", "继承编")
INDEX_HASH = "0c08029470aec7156f6fbaf6f60e2058ba2c00c062ca932bd19eac0d2353f9ce"


def git(cache, *args):
    return subprocess.check_output(["git", "--git-dir", str(cache), *args])


def sha(data):
    return hashlib.sha256(data).hexdigest()


def put(path, raw):
    if path.exists():
        if path.read_bytes() != raw:
            raise ValueError(f"{path.name} changed")
    else:
        with path.open("xb") as f:
            f.write(raw)


def dump(path, data):
    put(path, (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode())


def catalogue(cache, work):
    idx = (work / "index.json").read_bytes()
    if sha(idx) != INDEX_HASH:
        raise ValueError("B4 index mismatch")
    fresh = {x["title"]: x for x in json.loads(idx) if x["no"] in (23, 79)}
    for x in fresh.values():
        if (work / "data/cases" / (sha(x["url"].encode())[:16] + ".html")).exists():
            raise ValueError("already seen source")
    groups = {"G": [], "H": []}
    listing = git(cache, "ls-tree", "-rz", REV, "--", "司法解释/", "案例/")
    for row in listing.decode().split("\0"):
        if not row:
            continue
        meta, path = row.split("\t", 1)
        mode, kind, blob = meta.split()
        if not path.endswith(".md") or mode != "100644" or kind != "blob":
            continue
        url = f"{REMOTE}/blob/{REV}/{quote(path)}"
        info = dict(path=path, url=url, git_blob=blob)
        title = Path(path).stem
        if path.startswith("司法解释/最高人民法院关于适用《民法典》"):
            title = title.rsplit("(", 1)[0]
            family, = [f for f in FAMILIES if f in title]
            groups["G"].append(dict(title=title, **info, family=family))
        if path.startswith("案例/") and title in fresh:
            x = fresh[title]
            groups["H"].append(dict(title=title, **info, family="消费购物", official=x["url"], no=x["no"]))
    if len(groups["G"]) != 9 or len(set(x["family"] for x in groups["G"])) != 8 or len(groups["H"]) != 2:
        raise ValueError("catalogue mismatch")
    return groups


def fetch(cache, base, rows, prefix):
    report = []
    text = base / "text"
    text.mkdir(exist_ok=True)
    for row in rows:
        oid = row["git_blob"]
        data = git(cache, "cat-file", "blob", oid)
        data.decode("utf-8", errors="strict")
        if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != oid:
            raise ValueError("Git blob mismatch")
        file = text / (sha(row["url"].encode())[:16] + ".txt")
        put(file, data)
        report.append(dict(git_blob=oid, file=file.name, bytes=len(data), sha256=sha(data)))
    dump(base / (prefix + "inputs.json"), report)
    print("verified", len(report), "blobs", sum(x["bytes"] for x in report), "bytes")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dest", type=Path)
    p.add_argument("--work", type=Path, default=Path("/workspace/b4-work"))
    p.add_argument("--read", choices=["G","H"])
    args = p.parse_args()
    base = args.dest.resolve()
    if any((d / ".git").exists() for d in (base, *base.parents)
           if d not in (Path("/workspace"), Path("/tmp"))):
        raise ValueError("use a location outside a Git working tree")
    os.umask(0o077)
    base.mkdir(mode=0o700, exist_ok=True)
    cache = base / "upstream.git"
    if not cache.exists():
        subprocess.run(["git", "clone", "--bare", "--filter=blob:none", "--depth=1",
                        "--revision=" + REV, REMOTE + ".git", str(cache)], check=True)
    if git(cache, "remote", "get-url", "origin").decode().strip() != REMOTE + ".git":
        raise ValueError("remote mismatch")
    if git(cache, "rev-parse", "HEAD").decode().strip() != REV:
        raise ValueError("fork mismatch")
    groups = catalogue(cache, args.work)
    for key, prefix in (("G", ""), ("H", "case_")):
        rows = groups[key]
        meta = base / (prefix + "metadata.json")
        if args.read and not meta.exists():
            raise ValueError("freeze metadata first")
        dump(meta, rows)
        print(key, len(rows), sha(meta.read_bytes()))
        if key == args.read:
            fetch(cache, base, rows, prefix)


if __name__ == "__main__":
    main()
