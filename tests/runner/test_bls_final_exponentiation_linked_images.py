#!/usr/bin/env python3
"""Reject isolated mutations in the BLS final exponentiation wrapper, linked children and callers."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_final_exponentiation_linked_images as image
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
        raise ValueError("repeated BLS final exponentiation binding changed the thirteen profiles")

    def linux_inspector(isa, variant=""):
        runner = build / f"linux-{isa}" / f"runner{variant}"
        report = profiles[f"linux-{isa}{variant}"]
        children = {child: report[child.LEAF] for child in image.CALLEES}
        model = image.inspect(runner, "linux", isa, children, "llvm-nm", "llvm-objdump")

        def inspect(path):
            if image.inspect(path, "linux", isa, children, "llvm-nm", "llvm-objdump") != model:
                raise ValueError("runner BLS final exponentiation image differs")

        return runner, model, inspect

    for isa, variant in (("arm64", ""), ("x86_64", ""), ("x86_64", "-sha"), ("riscv64", "")):
        runner, (_, sites, offsets, _, table), inspect = linux_inspector(isa, variant)
        leaf, _ = image.linked.region("linux", runner, isa, image.LEAF, image.SIZES[isa], "llvm-nm")
        label = isa + variant
        for index, site in enumerate(sites):
            expect_rejected(runner, leaf + site + 1, directory / f"wrong-{label}-{index}-call",
                            inspect, "wrong final exponentiation call sequence")
        for child, delta in zip(image.CALLEES, offsets, strict=True):
            expect_rejected(runner, leaf + delta, directory / f"wrong-{label}-{child.LEAF}",
                            inspect, f"linked {child.LEAF} differs")
        for i in range(3):
            expect_rejected(runner, leaf + table + 8 * i, directory / f"wrong-{label}-exponent-{i}",
                            inspect, "incorrect exponent table")
        if isa == "riscv64":
            expect_rejected(runner, leaf + image.SIZES[isa], directory / "wrong-return-fetch-suffix",
                            inspect, "final exponentiation return fetch suffix differs")
        base, _ = image.linked.region("linux", runner, isa, image.PARENT, image.PARENT_SIZE[isa], "llvm-nm")
        for index, (incoming, setup) in enumerate(image.SETUPS[isa]):
            expect_rejected(runner, base + incoming + 1, directory / f"wrong-{label}-{index}-target",
                            inspect, "wrong final exponentiation calls")
            expect_rejected(runner, base + incoming - len(setup) // 2,
                            directory / f"wrong-{label}-{index}-argument", inspect, "wrong final exponentiation arguments")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.ROOT)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="final-exponentiation-mutations-") as temp:
        check(args.build, Path(temp), args.source_root)
