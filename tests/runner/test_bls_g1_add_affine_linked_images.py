#!/usr/bin/env python3
"""Reject isolated mutations in the mixed G1 addition wrapper, linked children and callers."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g1_add_affine_linked_images as image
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
        raise ValueError("repeated mixed G1 binding changed the thirteen profiles")

    def linux_inspector(isa, variant=""):
        runner = build / f"linux-{isa}" / f"runner{variant}"
        model = image.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump")

        def inspect(path):
            if image.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump") != model:
                raise ValueError("runner mixed-addition image differs")

        return runner, model, inspect

    x86, (_, sites, _, one, callers), inspect_x86 = linux_inspector("x86_64", "-sha")
    rv, _, inspect_rv = linux_inspector("riscv64")
    x86_base, _ = image.region("linux", x86, "x86_64", image.LEAF, image.SIZES["x86_64"], "llvm-nm")
    rv_base, _ = image.region("linux", rv, "riscv64", image.LEAF, image.SIZES["riscv64"], "llvm-nm")
    for site, name in ((sites[0], "wrong-scalar-target"), (sites[4], "wrong-double-target")):
        expect_rejected(x86, x86_base + site + 1, directory / name, inspect_x86,
                        "unexpected ordered affine-addition callees")
    expect_rejected(rv, rv_base + image.SIZES["riscv64"], directory / "wrong-return-fetch-suffix",
                    inspect_rv, "mixed-addition return fetch suffix differs")
    expect_rejected(x86, x86_base + one, directory / "wrong-montgomery-one",
                    inspect_x86, "Montgomery one differs")
    for caller, name in (("crypto_bls_aggregate_keys", "wrong-aggregate-output"),
                         ("crypto_bls_fast_aggregate_verify_cached", "wrong-cache-output")):
        base, _ = image.caller_region(x86, "linux", "x86_64", caller, image.CALLERS[caller]["x86_64"], "llvm-nm")
        expect_rejected(x86, base + callers[caller][0] - 1, directory / name,
                        inspect_x86, "runner mixed-addition image differs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.ROOT)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="g1-mixed-mutations-") as temp:
        check(args.build, Path(temp), args.source_root)
