#!/usr/bin/env python3
"""Reject isolated code, status, branch, callee and literal mutations in P-256 ECDH."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_p256_ecdh_linked_images as image
from test_p256_point_load_linked_images import expect_rejected


def check_isa(isa, build, root, directory):
    args = image.model(isa, root)
    expected, layout, _ = args
    for suffix in (("",) if isa == "riscv64" else ("", "-sha")):
        path = build / f"linux-{isa}" / ("runner" + suffix)

        def inspect(binary):
            return image.inspect(binary, "linux", isa, "llvm-nm", *args)

        result = inspect(path)
        base = result["entries"][image.ENTRY]
        sites = {name: base + image.natural(layout, name) for name in (
            "loadSite", "mulSite", "affineSite", "orderSite", "peerBranch", "rejectSite", "rejectTarget")}
        sites["return"] = base + len(expected[image.ENTRY]) - 1
        if isa == "riscv64":
            for symbol, code in expected.items():
                address = result["entries"][symbol] + len(code)
                expect_rejected(path, address, directory / f"{isa}-{symbol}-suffix",
                                inspect, f"{symbol} return fetch suffix differs")
        for site, address in sites.items():
            expect_rejected(path, address, directory / f"{isa}{suffix}-{site}",
                            inspect, f"{image.ENTRY} differs")
        for symbol in sorted(set(expected) - {image.ENTRY}):
            expect_rejected(path, result["entries"][symbol], directory / f"{isa}{suffix}-{symbol}",
                            inspect, f"{symbol} differs")
        expect_rejected(path, result["order"], directory / f"{isa}{suffix}-order", inspect, "order literal differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.ROOT)
    options = parser.parse_args()
    with TemporaryDirectory() as temp, ThreadPoolExecutor(max_workers=3) as pool:
        results = [pool.submit(check_isa, isa, options.build, options.source_root, Path(temp))
                   for isa in image.TARGETS]
        for job in results:
            job.result()


if __name__ == "__main__":
    main()
