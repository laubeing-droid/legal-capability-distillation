"""Synthetic archive checks only. These do not validate B4 or its algorithms."""

import hashlib
import stat
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from zipfile import ZipFile, ZipInfo

import intake


class IntakeTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.archive = self.base / "synthetic.zip"
        self.dest = self.base / "source"
        self.marker = self.base / "executed"
        trap = f"from pathlib import Path\nPath({str(self.marker)!r}).touch()\n"
        self.files = {"verify.py": trap, "handoff/fork_b4.py": trap, "handoff/NEXT.md": "测试"}

    def write_archive(self, prefix="", extra=None):
        with ZipFile(self.archive, "w") as z:
            for name, data in self.files.items():
                z.writestr(prefix + name, data)
            if extra is not None:
                z.writestr(extra, "unused")
        data = self.archive.read_bytes()
        self.size = len(data)
        self.digest = hashlib.sha256(data).hexdigest()

    def unpack(self):
        with patch.multiple(intake, EXPECTED_SIZE=self.size, EXPECTED_SHA256=self.digest):
            return intake.unpack(self.archive, self.dest)

    def rejected(self):
        with self.assertRaises((ValueError, OSError)):
            self.unpack()
        self.assertFalse(self.dest.exists() or self.dest.is_symlink())
        self.assertFalse(self.marker.exists())

    def test_extraction_does_not_execute_or_modify_source(self):
        for prefix in ("", "迁移包/"):
            with self.subTest(prefix=prefix):
                self.dest = self.base / ("nested" if prefix else "direct")
                self.write_archive(prefix)
                root = self.unpack()
                self.assertEqual(root, self.dest / prefix)
                for name, data in self.files.items():
                    self.assertEqual((root / name).read_text(encoding="utf-8"), data)
                self.assertFalse(self.marker.exists())
                self.assertEqual(hashlib.sha256(self.archive.read_bytes()).hexdigest(), self.digest)

    def test_wrong_size(self):
        self.write_archive()
        self.size += 1
        self.rejected()

    def test_wrong_digest(self):
        self.write_archive()
        self.digest = "0" * 64
        self.rejected()

    def test_existing_destination_untouched(self):
        self.write_archive()
        self.dest.mkdir()
        original = self.dest / "verify.py"
        original.write_bytes(b"original")
        with self.assertRaises((ValueError, OSError)):
            self.unpack()
        self.assertEqual(list(self.dest.iterdir()), [original])
        self.assertEqual(original.read_bytes(), b"original")

    def test_unsafe_paths(self):
        outside = self.base / "escaped"
        for name in ("../escaped", str(outside), r"..\escaped"):
            with self.subTest(name=name):
                self.write_archive(extra=name)
                self.rejected()
                self.assertFalse(outside.exists())

    def test_symlink(self):
        link = ZipInfo("link")
        link.create_system = 3
        link.external_attr = (stat.S_IFLNK | 0o777) << 16
        self.write_archive(extra=link)
        self.rejected()

    def test_duplicate(self):
        with self.assertWarnsRegex(UserWarning, "Duplicate name"):
            self.write_archive(extra="verify.py")
        self.rejected()

    def test_missing_handoff(self):
        del self.files["handoff/NEXT.md"]
        self.write_archive()
        self.rejected()
