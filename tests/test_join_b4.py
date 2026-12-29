"""Synthetic wrapper tests only. No B4 files are needed or read."""
import hashlib
from pathlib import Path
import stat
import tempfile
import unittest
from unittest.mock import patch
from zipfile import BadZipFile, ZIP_DEFLATED, ZIP_STORED, ZipFile

import intake
from join_b4 import join


class JoinTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        self.dest = base / "inbox" / "original.zip"
        self.a, self.b = base / "foo", base / "bar"
        self.wrap(self.a, "b4.001", b"abc")
        self.wrap(self.b, "b4.002", b"de")
        pin = patch.multiple(intake, EXPECTED_SIZE=5,
                             EXPECTED_SHA256=hashlib.sha256(b"abcde").hexdigest())
        pin.start()
        self.addCleanup(pin.stop)

    @staticmethod
    def wrap(path, name, data, compression=ZIP_STORED):
        with ZipFile(path, "w", compression=compression) as z:
            z.writestr(name, data)

    def test_reverse_input_order_and_permissions(self):
        join(self.b, self.a, self.dest)
        self.assertEqual(self.dest.read_bytes(), b"abcde")
        self.assertEqual(stat.S_IMODE(self.dest.stat().st_mode), 0o600)
        self.assertEqual(list(self.dest.parent.iterdir()), [self.dest])

    def test_existing_file_and_git_tree(self):
        self.dest.parent.mkdir()
        self.dest.write_bytes(b"preserve")
        with self.assertRaises(FileExistsError):
            join(self.a, self.b, self.dest)
        self.assertEqual(self.dest.read_bytes(), b"preserve")
        (self.dest.parent / ".git").touch()
        with self.assertRaises(ValueError):
            join(self.a, self.b, self.dest.parent / "new.zip")
        self.assertFalse((self.dest.parent / "new.zip").exists())

    def test_reject_invalid_parts(self):
        for args in (("b4.001", b"abc"), ("b4.002", b"ed"), ("b4.002", b"d"),
                     ("b4.002", b"def"), ("wrong", b"de"), ("b4.002", b"de", ZIP_DEFLATED)):
            with self.subTest(args=args):
                self.wrap(self.b, *args)
                with self.assertRaises(ValueError):
                    join(self.a, self.b, self.dest)
                self.assertFalse(self.dest.parent.exists())

    def test_reject_extra_member(self):
        with ZipFile(self.a, "a") as z:
            z.writestr("other", b"")
        with self.assertRaises(ValueError):
            join(self.a, self.b, self.dest)
        self.assertFalse(self.dest.exists())

    def test_reject_bad_crc_with_correct_payload(self):
        data = bytearray(self.a.read_bytes())
        data[data.index(b"PK\x01\x02") + 16] ^= 1  # corrupt central-directory CRC
        self.a.write_bytes(data)
        with self.assertRaises(BadZipFile):
            join(self.a, self.b, self.dest)
        self.assertFalse(self.dest.exists())
