#!/usr/bin/env python3
"""Compare two linked executions on each core profile using Unicorn 2.1.4.

Use the production runners on Linux and Windows and link the same archive
entry on macOS. Slide the whole executable text section by one page-aligned
delta. All code and constants used by the core must be inside that section.
"""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_secp256k1_sign_linked_images import (
    PREFIX, PUBLIC_SITES, ROOT, SIZES, child_images, constants, executable, modeled, profiles, symbols,
)
from check_sha256_linked_images import expected_model


def grant_image(arch, profile, addresses, slide, size):
    """One permission byte per linked byte, read = 1 and execute = 4."""
    rights = bytearray(size)

    def allow(name, length, permission, offset=0):
        start = addresses[name] + slide + offset
        require(0 <= start <= size - length, f"bad placement for {name}")
        rights[start:start+length] = bytes([permission]) * length

    for name in ("crypto_hmac_key", "crypto_hmac_finish", "crypto_sha256"):
        require(name in addresses, f"missing {name}")
    variant = "-sha" if profile.endswith("-sha") else ""
    sha, end, _ = expected_model(arch, variant, ROOT)
    allow("crypto_sha256", len(sha), 1)
    allow("crypto_sha256", end, 5)
    for routine in ("entry", "key", "finish"):
        name = "crypto_hmac_" + ("sha256" if routine == "entry" else routine)
        allow(name, len(modeled(ROOT, arch, routine)), 4)
    for name, code in child_images(ROOT, arch):
        allow(name, len(code), 4)
    for op in SIZES:
        allow(PREFIX + op, SIZES[op][arch], 4)
    allow(PREFIX + "public_key", len(constants()), 1, PUBLIC_SITES[arch][4])
    return rights


def trace(binary, system, arch, helper, vectors, program, profile):
    sect = "__text" if system == "macos" else ".text"
    sections = subprocess.check_output(["llvm-objdump", "-h", binary], text=True).splitlines()
    row, = [line.split() for line in sections if line.split()[1:2] == [sect]]
    length, addr = (int(s, 16) for s in row[2:4])
    code = executable(binary, system, arch, addr, length)
    slide = 0x200000 - (addr & ~0xffff)
    image = bytearray(8 << 20)
    start = addr + slide
    require(start + length <= len(image), "oversize executable text")
    image[start:start+length] = code
    locations = symbols(binary)
    rights = grant_image(arch, profile, locations, slide, len(image))
    program.write_bytes(image + rights)
    wanted = ("crypto_secp256k1_sign", "crypto_hmac_sha256", "crypto_secp256k1_point_mul",
              "crypto_secp256k1_point_affine", "crypto_secp256k1_verify")
    require(all(addr <= locations[name] < addr + length for name in wanted), "invalid core symbol")
    isa = ("x86_64", "arm64", "riscv64").index(arch)
    subprocess.run([helper, str(isa), *(hex(locations[name] + slide + 0x80000000) for name in wanted), program,
                    vectors / "sign.bin", vectors / "verify.bin"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("helper", type=Path)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("--isa", choices=("x86_64", "arm64", "riscv64"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        for arch in ("x86_64", "arm64", "riscv64"):
            if args.isa and args.isa != arch:
                continue
            for system, profile, archive, binary in profiles(args.build, Path(temp), arch):
                print(profile, flush=True)
                trace(binary, system, arch, args.helper, args.vectors, Path(temp) / "image", profile)
