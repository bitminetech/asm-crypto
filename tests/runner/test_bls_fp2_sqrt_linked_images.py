#!/usr/bin/env python3
"""Reject isolated mutations in the Fp2 square root wrapper, linked children and callers."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_sqrt_linked_images as image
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
    def archive_configuration():
        return (image.addition.artifacts.CORE_OBJECTS, image.multiply.binder.CORE_OBJECTS,
                image.multiply.binder.LEAF, image.multiply.binder.LAYOUT)

    before = archive_configuration()
    profiles = image.check(build, "llvm-nm", root)
    if len(profiles) != 13 or image.check(build, "llvm-nm", root) != profiles:
        raise ValueError("repeated Fp2 square root binding changed the thirteen profiles")
    if archive_configuration() != before:
        raise ValueError("Fp2 square root binder changed the shared archive configuration")

    def linux_inspector(isa, accelerated=False):
        profile = f"linux-{isa}"
        variant = "-sha" if accelerated else ""
        record = profiles[profile + variant]
        receipts = {child: record[child.LEAF] for child, _, _ in image.CHILDREN}

        def inspect(path):
            return image.inspect(path, "linux", isa, receipts, "llvm-nm", "llvm-objdump", accelerated)

        return build / profile / f"runner{variant}", inspect

    x86, inspect_x86 = linux_inspector("x86_64", accelerated=True)
    rv, inspect_rv = linux_inspector("riscv64")
    x86_base, _ = image.region("linux", x86, "x86_64", image.LEAF, image.SIZES["x86_64"], "llvm-nm")
    rv_base, _ = image.region("linux", rv, "riscv64", image.LEAF, image.SIZES["riscv64"], "llvm-nm")
    _, sites, _, constants = inspect_x86(x86)
    inspect_rv(rv)
    expect_rejected(x86, x86_base + sites[0] + 1, directory / "wrong-scalar-target",
                    inspect_x86, "ordered Fp2-sqrt child calls differ")
    expect_rejected(rv, rv_base + image.SIZES["riscv64"], directory / "wrong-return-fetch-suffix",
                    inspect_rv, "unexpected return fetch suffix")
    expect_rejected(x86, x86_base + constants[1][1], directory / "wrong-half-constant",
                    inspect_x86, "Half differs")
    caller = "crypto_bls_simple_swu"
    caller_base, _ = image.region("linux", x86, "x86_64", caller, image.CALLERS[caller][1]["x86_64"], "llvm-nm")
    caller_site = image.CALLER_SETUP["x86_64"][caller][0][0]
    expect_rejected(x86, caller_base + caller_site - 1, directory / "wrong-swu-caller-argument",
                    inspect_x86, "production Fp2 square root caller setup differs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.ROOT)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="fp2-sqrt-mutations-") as temp:
        check(args.build, Path(temp), args.source_root)
