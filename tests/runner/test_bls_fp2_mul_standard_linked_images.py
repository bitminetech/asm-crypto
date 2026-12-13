#!/usr/bin/env python3
"""Reject isolated mutations in the Fp2 multiplication wrapper."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_fp2_mul_standard_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position


def reject(directory, original, isa, name, symbol, size, offset, reason):
    address, _ = image.linked.region("linux", original, isa, symbol, size, "llvm-nm")
    data = bytearray(original.read_bytes())
    data[position(data, address + offset)] ^= 1
    mutated = directory / name
    mutated.write_bytes(data)
    try:
        image.inspect(mutated, "linux", isa, "llvm-nm", "llvm-objdump", False)
    except ValueError as error:
        if reason not in str(error):
            raise
        print(f"PASS rejected {name} mutation")
    else:
        raise ValueError(f"{name}: mutation was accepted")


def check(build, directory):
    profiles, _ = image.verify(build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    repeated, _ = image.verify(build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    if repeated != profiles:
        raise ValueError("repeated Fp2 multiplication binding changed the artifacts")
    x86 = build / "linux-x86_64/runner"
    arm = build / "linux-arm64/runner"
    rv = build / "linux-riscv64/runner"
    _, sites, _, _, _ = image.inspect(x86, "linux", "x86_64", "llvm-nm", "llvm-objdump", False)
    image.inspect(rv, "linux", "riscv64", "llvm-nm", "llvm-objdump", False)
    reject(directory, x86, "x86_64", "wrong-scalar-target", image.LEAF, image.SIZES["x86_64"],
           sites[0] + 1, "unexpected ordered scalar callees")
    reject(directory, rv, "riscv64", "wrong-return-fetch-suffix", image.LEAF, image.SIZES["riscv64"],
           image.SIZES["riscv64"], "unexpected return fetch suffix")

    _, _, _, tables, _ = image.inspect(arm, "linux", "arm64", "llvm-nm", "llvm-objdump", False)
    reject(directory, arm, "arm64", "wrong-modulus-literal", image.LEAF, image.SIZES["arm64"],
           tables[0], "incorrect Fp2 multiplication literal")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    args = parser.parse_args()
    with TemporaryDirectory() as scratch:
        check(args.build, Path(scratch))
