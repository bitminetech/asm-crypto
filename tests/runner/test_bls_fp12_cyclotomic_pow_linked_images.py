#!/usr/bin/env python3
"""Reject isolated mutations in the Fp12 cyclotomic pow wrapper, linked children and callers."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp12_cyclotomic_pow_linked_images as image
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
        raise ValueError("repeated Fp12 cyclotomic pow binding changed the thirteen profiles")

    def linux_inspector(isa, variant=""):
        runner = build / f"linux-{isa}" / f"runner{variant}"
        report = profiles[f"linux-{isa}{variant}"]
        children = {child: report[child.LEAF] for child in image.CALLEES}
        model = image.inspect(runner, "linux", isa, children, "llvm-nm", "llvm-objdump")

        def inspect(path):
            if image.inspect(path, "linux", isa, children, "llvm-nm", "llvm-objdump") != model:
                raise ValueError("runner Fp12 cyclotomic pow image differs")

        return runner, model, inspect

    for isa, variant in (("arm64", ""), ("x86_64", "-sha"), ("riscv64", "")):
        runner, (_, sites, offsets, _, one), inspect = linux_inspector(isa, variant)
        leaf, _ = image.linked.region("linux", runner, isa, image.LEAF, image.SIZES[isa], "llvm-nm")
        if isa == "x86_64":
            for i, operation in enumerate(("square", "mul")):
                expect_rejected(runner, leaf + sites[i] + 1, directory / f"wrong-{operation}-target",
                                inspect, "wrong square/multiply calls")
                expect_rejected(runner, leaf + offsets[i], directory / f"wrong-{operation}-image",
                                inspect, f"linked {image.CALLEES[i].LEAF} differs")
        if isa == "riscv64":
            expect_rejected(runner, leaf + image.SIZES[isa], directory / "wrong-return-fetch-suffix",
                            inspect, "cyclotomic pow return fetch suffix differs")
            expect_rejected(runner, leaf + one, directory / "wrong-one", inspect, "incorrect Montgomery one")
        base, _ = image.linked.region("linux", runner, isa, image.PARENT, image.PARENT_SIZE[isa], "llvm-nm")
        for index, (incoming, setup) in enumerate(image.SETUPS[isa]):
            expect_rejected(runner, base + incoming + 1, directory / f"wrong-{isa}-{index}-target",
                            inspect, "wrong cyclotomic pow calls")
            expect_rejected(runner, base + incoming - len(setup) // 2,
                            directory / f"wrong-{isa}-{index}-argument", inspect, "wrong cyclotomic pow arguments")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.ROOT)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="fp12-cyclotomic_pow-mutations-") as temp:
        check(args.build, Path(temp), args.source_root)
