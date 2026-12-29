"""Offline synthetic browser check, run separately with Playwright + Chromium."""
from hashlib import sha256
from pathlib import Path
from shutil import which
from tempfile import TemporaryDirectory
from unittest.mock import patch
from zipfile import ZipFile, ZipInfo
import sys

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import intake
from join_b4 import join


def check():
    with TemporaryDirectory() as tmp, sync_playwright() as pw:
        base = Path(tmp)
        sample = base / "synthetic.zip"
        with ZipFile(sample, "w") as z:
            for name in intake.REQUIRED:
                z.writestr(ZipInfo(name), b"fixture")
        size = intake.EXPECTED_SIZE - sample.stat().st_size - 76 - 2 * len("pad")
        with ZipFile(sample, "a") as z:
            z.writestr(ZipInfo("pad"), bytes(range(256)) * (size // 256) + bytes(size % 256))
        assert sample.stat().st_size == intake.EXPECTED_SIZE
        digest = sha256(sample.read_bytes()).hexdigest()
        html = ROOT / "B4-split.html"
        assert html.read_text().count(intake.EXPECTED_SHA256) == 1
        browser = pw.chromium.launch(executable_path=which("chromium"))
        page = browser.new_page(offline=True)
        page.set_default_timeout(8000)
        requests = []
        # Managed Chromium blocks file://. Serve only these in-memory test documents.
        def serve(route):
            if route.request.url in ("http://localhost/original", "http://localhost/fixture"):
                content = html.read_text()
                if route.request.url.endswith("/fixture"):
                    content = content.replace(intake.EXPECTED_SHA256, digest)
                route.fulfill(content_type="text/html; charset=utf-8", body=content)
            else:
                requests.append(route.request.url)
                route.abort()
        page.route("**/*", serve)
        page.goto("http://localhost/original")
        page.set_input_files("#source", sample)
        page.wait_for_selector('output:has-text("SHA256 不符")')
        assert page.locator("a").count() == 0
        print("Original page rejected wrong digest at correct size")
        page.goto("http://localhost/fixture")
        page.set_input_files("#source", sample)
        outputs = []
        for i in (1, 2):
            with page.expect_download() as event:
                page.locator("a").nth(i-1).click()
            d = event.value
            path = base / d.suggested_filename
            d.save_as(path)
            assert path.stat().st_size < 20_000_000
            print(path.name, path.stat().st_size, "bytes")
            outputs.append(path)
        result = base / "result.zip"
        with patch.object(intake, "EXPECTED_SHA256", digest):
            join(outputs[1], outputs[0], result)
            assert result.read_bytes() == sample.read_bytes()
            assert intake.unpack(result, base / "out") == base / "out"
        assert not requests, requests
        print("Synthetic round trip byte-identical, SHA256", digest, "network requests", len(requests))
        page.set_input_files("#source", html)
        assert "文件大小不符" in page.inner_text("output") and page.locator("a").count() == 0
        print("Wrong size rejected and prior download links cleared")
        browser.close()


if __name__ == "__main__":
    check()
