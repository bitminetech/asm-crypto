#!/usr/bin/env python3
"""Reject isolated mutations in the square wrapper and production callers."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_fp2_square_standard_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position


def reject(directory, original, isa, name, symbol, size, offset, reason, *, caller=False):
    address, _ = image.linked.region("linux", original, isa, symbol, size, "llvm-nm")
    data = bytearray(original.read_bytes())
    data[position(data, address + offset)] ^= 1
    mutated = directory / name
    mutated.write_bytes(data)
    try:
        if caller:
            image.inspect_callers(mutated, "linux", isa, "llvm-nm", "llvm-objdump")
        else:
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
        raise ValueError("repeated Fp2 square binding changed the artifacts")
    x86 = build / "linux-x86_64/runner"
    arm = build / "linux-arm64/runner"
    rv = build / "linux-riscv64/runner"
    _, sites, _ = image.inspect(x86, "linux", "x86_64", "llvm-nm", "llvm-objdump", False)
    image.inspect(rv, "linux", "riscv64", "llvm-nm", "llvm-objdump", False)
    reject(directory, x86, "x86_64", "wrong-scalar-target", image.LEAF, image.SIZES["x86_64"],
           sites[0] + 1, "unexpected ordered scalar callees")
    reject(directory, rv, "riscv64", "wrong-return-fetch-suffix", image.LEAF, image.SIZES["riscv64"],
           image.SIZES["riscv64"], "unexpected return fetch suffix")

    image.inspect_callers(x86, "linux", "x86_64", "llvm-nm", "llvm-objdump")
    image.inspect_callers(arm, "linux", "arm64", "llvm-nm", "llvm-objdump")
    size, direct_sites = image.CALLERS["x86_64"]["fp6_inverse"]
    reject(directory, x86, "x86_64", "wrong-direct-fp6-inverse-argument", "crypto_bls_fp6_inverse",
           size, direct_sites[0][0] - 1, "Fp2 square call sites or argument setup differ", caller=True)
    size, alias_sites = image.CALLERS["arm64"]["g2_double"]
    reject(directory, arm, "arm64", "wrong-alias-caller-argument", "crypto_bls_g2_double",
           size, alias_sites[1][0] - 3, "Fp2 square call sites or argument setup differ", caller=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    args = parser.parse_args()
    with TemporaryDirectory() as scratch:
        check(args.build, Path(scratch))
