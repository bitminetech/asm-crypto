#!/usr/bin/env python3
"""Reject isolated mutations in the Fp12 product wrapper, linked Fp6 children and callers."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp12_mul_standard_linked_images as image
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
        raise ValueError("repeated Fp12 product binding changed the thirteen profiles")

    def linux_inspector(isa, variant=""):
        runner = build / f"linux-{isa}" / f"runner{variant}"
        report = profiles[f"linux-{isa}{variant}"]
        children = {child: report[child.LEAF] for child, _ in image.CALLEES}
        model = image.inspect(runner, "linux", isa, children, "llvm-nm", "llvm-objdump")

        def inspect(path):
            if image.inspect(path, "linux", isa, children, "llvm-nm", "llvm-objdump") != model:
                raise ValueError("runner Fp12 product image differs")

        return runner, model, inspect

    x86, (_, sites, _, incoming), inspect_x86 = linux_inspector("x86_64", "-sha")
    rv, _, inspect_rv = linux_inspector("riscv64")
    arm, _, inspect_arm = linux_inspector("arm64")
    x86_base, _ = image.region("linux", x86, "x86_64", image.LEAF, image.SIZES["x86_64"], "llvm-nm")
    rv_base, _ = image.region("linux", rv, "riscv64", image.LEAF, image.SIZES["riscv64"], "llvm-nm")
    arm_base, _ = image.region("linux", arm, "arm64", image.mul.LEAF, image.mul.SIZES["arm64"], "llvm-nm")
    for site, name in ((sites[0], "wrong-product-target"), (sites[3], "wrong-add-target")):
        expect_rejected(x86, x86_base + site + 1, directory / name, inspect_x86,
                        "unexpected ordered field callees")
    expect_rejected(rv, rv_base + image.SIZES["riscv64"], directory / "wrong-return-fetch-suffix",
                    inspect_rv, "Fp12 product return fetch suffix differs")
    expect_rejected(arm, arm_base, directory / "wrong-mul-image", inspect_arm,
                    "differs from its checked image")
    for symbol, calls in incoming.items():
        base, _ = image.BINDER.symbol(x86, "llvm-nm", leaf=symbol, elf=True)
        for site, setup in calls:
            expect_rejected(x86, base + site + 1, directory / f"wrong-{symbol}-{site}-target",
                            inspect_x86, f"{symbol} product call differs")
            expect_rejected(x86, base + site - len(setup) // 2, directory / f"wrong-{symbol}-{site}-argument",
                            inspect_x86, f"{symbol} product arguments differ")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.ROOT)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="fp12-mul-mutations-") as temp:
        check(args.build, Path(temp), args.source_root)
