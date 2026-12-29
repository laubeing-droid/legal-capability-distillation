"""Pin a title-only corpus; the default mode never retrieves any case text."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

REV = "2d99efa06834ea016c0a0c9bd3a475233bc65ee9"
REMOTE = "https://github.com/jasonhe2004/court-guiding-cases"
MANIFEST = "7fb483f487a2722791518eaeb2f3515628e1af33d334243953c3f9d9395a7e87"
INDEX = "0c08029470aec7156f6fbaf6f60e2058ba2c00c062ca932bd19eac0d2353f9ce"
H = "8ee85e614f9342732db873a5d3b9bf78ef508f98ddd2fede9351b6036ac8107c"
# First matching title expression, no inference from the contents.
FAMILIES = [
    ("赔偿", "赔偿|损害责任|生命权|安全保障义务|机动车交通事故责任"),
    ("借贷", "借款|借贷"),
    ("执行", "执行|财产保全扣划"),
    ("劳动", "劳动争议|劳动合同|劳动关系|劳动报酬"),
    ("保险", "保险人代位求偿"),
    ("商事", "买卖合同|居间合同|施工合同|股东资格|公司决议|公司解散|劳务合同|海上货物运输合同|海难救助"),
    ("知识产权与竞争", "侵害|侵犯植物新品种权|专利|商标|技术秘密|不正当竞争|擅自使用|虚假宣传|垄断|市场支配地位"),
    ("个人信息", "个人信息"),
    ("公益诉讼", "公益诉讼"),
    ("破产", "破产|别除权"),
    ("司法程序", "撤销之诉|仲裁|申请承认"),
    ("行政", "行政|履行|收回国有土地|拒绝授予"),
]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def checked(b, expected):
    if sha(b) != expected:
        raise ValueError("metadata SHA256 mismatch")
    return json.loads(b)


def put(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError("refusing to replace " + path.name)
    else:
        with path.open("xb") as f:
            f.write(data)


def dump(path, doc):
    raw = (json.dumps(doc, ensure_ascii=False, indent=2) + "\n").encode()
    put(path, raw)
    print(path.name, len(doc), len(raw), sha(raw))


def git(cache, *args, **kwargs):
    return subprocess.check_output(["git", "--git-dir", str(cache), *args], **kwargs)


def compact(s):
    return re.sub(r"\s+", "", s)


def build(cache, orig, h_path):
    index = checked((orig / "B4/index.json").read_bytes(), INDEX)
    official = {x["url"]: x for x in index}
    if len(official) != 266:
        raise ValueError("B4 index count")
    old = {x["url"]: x["sha256"] for p in ("case", "fresh", "d", "e", "f")
           for x in json.loads((orig / f"B4/logs/{p}files.json").read_bytes())}
    h = checked(h_path.read_bytes(), H)
    old_urls = set(old) | {x["official"] for x in h}
    b1 = [(p.stem, compact(p.read_text())) for p in (orig / "B1/records").glob("*.html")]
    if len(old) != 146 or len(old_urls) != 148 or len(b1) != 3:
        raise ValueError("prior materials missing")
    rows = checked(git(cache, "show", REV + ":reports/manifest.json"), MANIFEST)["items"]
    files = {}
    for row in git(cache, "ls-tree", "-rz", REV, "--", "data/").decode().split("\0"):
        if row:
            fields, path = row.split("\t")
            mode, kind, oid = fields.split()
            if mode == "100644" and kind == "blob":
                files[path] = oid
    if len(rows) != 293 or len(set(x["raw_sha256"] for x in rows)) != 293:
        raise ValueError("catalogue count")
    mapped = set()
    prior = set()
    known, reserve = [], []
    for item in rows:
        link = item["url"]
        found = re.fullmatch(r"指导性?案例\s*第?\s*(\d+)号[：:](.*)", item["title"], re.S)
        if not found:
            continue
        n = int(found[1])
        title = " ".join(found[2].split())
        if link != f"https://www.court.gov.cn/shenpan/xiangqing/{item['doc_id']}.html":
            raise ValueError("unrecognized authority")
        if link in official:
            x = official[link]
            if n != x["no"] or not compact(title).startswith(compact(x["title"])):
                raise ValueError("identity mismatch")
            mapped.add(link)
        if link in old:
            if item["raw_sha256"] != old[link]:
                raise ValueError("prior official page digest mismatch")
            prior.add(link)
        if link in old_urls or n in {190, 291}:
            continue
        if any(item["doc_id"] == key or compact(title) in text for key, text in b1):
            raise ValueError("overlap with B1")
        path = f"data/GC-{n}.md"
        family = next((f for f, pattern in FAMILIES if re.search(pattern, title)), "其他")
        data = dict(title=title, path=path, url=f"{REMOTE}/blob/{REV}/{path}",
                    git_blob=files[path], family=family, no=n, official=link,
                    raw_sha256=item["raw_sha256"])
        (known if link in official else reserve).append(data)
    if len(mapped) != 266 or len(prior) != 146 or len(known) != 117 or len(reserve) != 12:
        raise ValueError("unexpected selection")
    for key in ("no", "title", "git_blob", "official"):
        if len({x[key] for x in known + reserve}) != 129:
            raise ValueError("non-unique " + key)
    return known, reserve


def unavailable(cache, rows):
    # No checkout, no retrieval. Merely test current local object presence.
    request = "".join(x["git_blob"] + "\n" for x in rows)
    reply = git(cache, "cat-file", "--batch-check=%(objectname) %(objectsize)",
                env=dict(os.environ, GIT_NO_LAZY_FETCH="1"), input=request, text=True)
    return sum(r.endswith(" missing") for r in reply.splitlines())


def read(cache, base, rows):
    target = base / "text"
    target.mkdir(exist_ok=True)
    receipts = []
    for x in rows:
        raw = git(cache, "cat-file", "blob", x["git_blob"])
        raw.decode("utf-8", errors="strict")
        if hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() != x["git_blob"]:
            raise ValueError("Git blob mismatch")
        path = target / (sha(x["url"].encode())[:16] + ".txt")
        put(path, raw)
        receipts.append(dict(no=x["no"], git_blob=x["git_blob"], file=path.name,
                             bytes=len(raw), sha256=sha(raw)))
    dump(base / ("inputs-" + sha(",".join(str(x["no"]) for x in rows).encode())[:16] + ".json"), receipts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--original", type=Path, default=Path("/workspace/b4-original"))
    parser.add_argument("--h", type=Path, default=Path("/workspace/b5-sources/case_metadata.json"))
    parser.add_argument("--read", type=int, nargs="+", help="Only after freezing; list case numbers to read")
    args = parser.parse_args()
    os.umask(0o077)
    base = args.dest.resolve()
    if any((d / ".git").exists() for d in (base, *base.parents) if d not in (Path("/workspace"), Path("/tmp"))):
        raise ValueError("outside working tree only")
    base.mkdir(exist_ok=True)
    cache = base / "court-guiding-cases.git"
    if not cache.exists():
        subprocess.run(["git", "clone", "--bare", "--filter=blob:none", "--depth=1",
                        "--revision=" + REV, REMOTE + ".git", str(cache)], check=True)
    if git(cache, "rev-parse", "HEAD").decode().strip() != REV or git(cache, "remote", "get-url", "origin").decode().strip() != REMOTE + ".git":
        raise ValueError("upstream mismatch")
    known, reserve = build(cache, args.original, args.h)
    for name, group in [("metadata.json", known), ("reserve.json", reserve)]:
        path = base / name
        if args.read and not path.exists():
            raise ValueError("produce and freeze metadata first")
        dump(path, group)
        print("local missing", unavailable(cache, group), "of", len(group), dict(Counter(x["family"] for x in group)))
    if args.read:
        by_no = {x["no"]: x for x in known + reserve}
        if len(set(args.read)) != len(args.read) or not set(args.read) <= set(by_no):
            raise ValueError("unlisted or duplicated case")
        read(cache, base, [by_no[n] for n in args.read])


if __name__ == "__main__":
    main()
