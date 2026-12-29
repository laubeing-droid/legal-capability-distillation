"""Reassemble the two offline B4 wrappers. Never unpack or execute the original."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
from tempfile import NamedTemporaryFile
from zipfile import BadZipFile, ZIP_STORED, ZipFile

import intake


def join(first: Path, second: Path, dest: Path) -> None:
    parent = dest.parent.resolve()
    # Cloud mounts empty .git guards at the two writable roots.
    if any((p / ".git").exists() for p in (parent, *parent.parents)
           if p not in (Path("/workspace"), Path("/tmp"))):
        raise ValueError("use a private destination outside Git")
    dest = parent / dest.name
    if dest.exists() or dest.is_symlink():
        raise FileExistsError("destination already exists")
    size = intake.EXPECTED_SIZE
    lengths = {"b4.001": (size + 1) // 2, "b4.002": size // 2}
    parts = {}
    for path in (first, second):
        if path.stat().st_size > lengths["b4.001"] + 65536:
            raise ValueError("oversized wrapper")
        with ZipFile(path) as z:
            member, = z.infolist()
            name = member.orig_filename
            if (name not in lengths or name in parts or member.flag_bits & 1
                    or stat.S_IFMT(member.external_attr >> 16) not in (0, stat.S_IFREG)
                    or member.compress_type != ZIP_STORED
                    or member.file_size != lengths[name] or member.compress_size != lengths[name]):
                raise ValueError("unexpected part, length or encoding")
            parts[name] = z.read(member)  # reading to EOF verifies the ZIP CRC
    data = parts["b4.001"] + parts["b4.002"]
    if len(data) != size or hashlib.sha256(data).hexdigest() != intake.EXPECTED_SHA256:
        raise ValueError("original archive length or SHA256 mismatch")

    parent.mkdir(mode=0o700, exist_ok=True)
    with NamedTemporaryFile(dir=parent) as tmp:
        os.fchmod(tmp.fileno(), 0o600)
        tmp.write(data)
        tmp.flush()
        os.fsync(tmp.fileno())
        os.link(tmp.name, dest)  # atomic publication without overwriting


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("first", "second", "destination"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    try:
        join(args.first, args.second, args.destination)
    except (OSError, ValueError, BadZipFile, RuntimeError) as error:
        parser.error(str(error))
    print(json.dumps(dict(size=intake.EXPECTED_SIZE, sha256=intake.EXPECTED_SHA256)))
