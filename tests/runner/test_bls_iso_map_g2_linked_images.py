#!/usr/bin/env python3
"""Reject isolated mutations in the G2 isogeny wrapper, linked children and callers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_iso_map_g2_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position


def expect_rejected(path, address, destination, inspect, reason):
    data = bytearray(path.read_bytes())
    data[position(data, address)] ^= 1
    destination.write_bytes(data)
    try:
        inspect(destination)
    except ValueError as error:
        if reason not in str(error):
            raise
    else:
        raise ValueError(f"{destination.name}: mutation was accepted")
    print(f"PASS rejected {destination.name} mutation")


def check(build, directory, root):
    profiles = image.check(build, "llvm-nm", root)
    if len(profiles) != 13 or image.check(build, "llvm-nm", root) != profiles:
        raise ValueError("repeated G2 isogeny binding changed the thirteen profiles")

    def linux_inspector(isa, variant=""):
        runner = build / f"linux-{isa}" / f"runner{variant}"
        report = profiles[f"linux-{isa}{variant}"]
        children = {child: report[child.LEAF] for child, _ in image.CALLEES}
        model = image.inspect(runner, "linux", isa, children, "llvm-nm", "llvm-objdump")

        def inspect(path):
            if image.inspect(path, "linux", isa, children, "llvm-nm", "llvm-objdump") != model:
                raise ValueError("runner G2 isogeny image differs")

        return runner, model, inspect

    def check_profile(isa, variant):
        runner, (_, sites, offsets, parents, table), inspect = linux_inspector(isa, variant)
        leaf, _ = image.region("linux", runner, isa, image.LEAF, image.SIZES[isa], "llvm-nm")
        label = isa + variant
        for index, site in enumerate(sites):
            expect_rejected(runner, leaf + site + 1, directory / f"wrong-{label}-{index}-call",
                            inspect, "unexpected ordered field callees")
        for (child, _), delta in zip(image.CALLEES, offsets, strict=True):
            expect_rejected(runner, leaf + delta, directory / f"wrong-{label}-{child.LEAF}",
                            inspect, f"{child.LEAF} differs")
        for i in range(26):
            expect_rejected(runner, leaf + table + 48 * i, directory / f"wrong-{label}-coefficient-{i}",
                            inspect, "isogeny coefficients differ")
        if isa == "riscv64":
            expect_rejected(runner, leaf + image.SIZES[isa], directory / "wrong-return-fetch-suffix",
                            inspect, "G2 isogeny return fetch suffix differs")
        parent = "crypto_bls_hash_to_g2_point"
        base, _ = image.region("linux", runner, isa, parent, image.PARENTS[parent][1][isa], "llvm-nm")
        for index, incoming in enumerate(parents[parent][0]):
            expect_rejected(runner, base + incoming + 1, directory / f"wrong-{label}-{index}-target",
                            inspect, f"expected 2 {parent} calls")
            expect_rejected(runner, base + incoming - 1, directory / f"wrong-{label}-{index}-argument",
                            inspect, "hash-to-G2 input/output setup differs")

    def check_isa(isa):
        check_profile(isa, "")
        if isa == "x86_64":
            check_profile(isa, "-sha")

    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(check_isa, image.SIZES))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.ROOT)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="final-exponentiation-mutations-") as temp:
        check(args.build, Path(temp), args.source_root)
