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
from check_secp256k1_sign_linked_images import executable, profiles, symbols


def trace(binary, system, arch, helper, vectors, program):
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
    program.write_bytes(image)
    locations = symbols(binary)
    wanted = ("crypto_secp256k1_sign", "crypto_hmac_sha256", "crypto_secp256k1_point_mul",
              "crypto_secp256k1_point_affine", "crypto_secp256k1_verify")
    require(all(addr <= locations[name] < addr + length for name in wanted), "invalid core symbol")
    isa = ("x86_64", "arm64", "riscv64").index(arch)
    subprocess.run([helper, str(isa), *(hex(locations[name] + slide) for name in wanted), program,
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
                trace(binary, system, arch, args.helper, args.vectors, Path(temp) / "image")
