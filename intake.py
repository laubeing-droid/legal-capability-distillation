"""Verify the pinned handoff before extracting it. Never execute archive code."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import stat
import zipfile

EXPECTED_SIZE = 39_643_447
EXPECTED_SHA256 = "8bdde518e09b30b03dceb3e855cf497d7ad607481b9dd52e85545a435afad310"
REQUIRED = ("verify.py", "handoff/fork_b4.py", "handoff/NEXT.md")


def unpack(archive: Path, dest: Path) -> Path:
    # Hash and extract the same bounded snapshot even if the mount changes.
    with archive.open("rb") as src:
        data = src.read(EXPECTED_SIZE + 1)
    if len(data) != EXPECTED_SIZE:
        raise ValueError("unexpected archive length")
    if hashlib.sha256(data).hexdigest() != EXPECTED_SHA256:
        raise ValueError("SHA256 mismatch")
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        entries = z.infolist()
        if len(entries) > 100_000 or sum(m.file_size for m in entries) > 4 * 1024**3:
            raise ValueError("extraction limit exceeded")
        seen = set()
        for m in entries:
            name = m.orig_filename.removesuffix("/")
            kind = stat.S_IFMT(m.external_attr >> 16)
            if (name in seen or "\\" in name or ":" in name or "\x00" in name
                    or any(s in ("", ".", "..") for s in name.split("/"))
                    or kind not in (0, stat.S_IFDIR if m.is_dir() else stat.S_IFREG)
                    or m.flag_bits & 1 or (m.is_dir() and m.file_size)):
                raise ValueError("unsafe or duplicate archive member")
            seen.add(name)
        # mkdir is exclusive. Never clear or reuse an existing destination.
        dest.mkdir(mode=0o700)
        try:
            for m in entries:
                path = dest / m.filename
                if m.is_dir():
                    path.mkdir(parents=True, exist_ok=True)
                    continue
                path.parent.mkdir(parents=True, exist_ok=True)
                with z.open(m) as src, path.open("xb") as out:
                    shutil.copyfileobj(src, out)
                if path.stat().st_size != m.file_size:
                    raise ValueError("incomplete member")
            roots = [p.parent for p in dest.rglob("verify.py")
                     if all((p.parent / f).is_file() for f in REQUIRED)]
            if len(roots) != 1:
                raise ValueError("handoff root missing or ambiguous")
            return roots[0]
        except BaseException:
            shutil.rmtree(dest)
            raise


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    dest = args.destination.absolute()
    if any((p / ".git").exists() for p in dest.resolve().parents
           if p != Path("/workspace")):
        parser.error("use a private location outside Git")
    os.umask(0o077)
    try:
        root = unpack(args.archive, dest)
    except (OSError, ValueError, zipfile.BadZipFile) as error:
        parser.error(str(error))
    print(json.dumps(dict(root=str(root), size=EXPECTED_SIZE, sha256=EXPECTED_SHA256)))
