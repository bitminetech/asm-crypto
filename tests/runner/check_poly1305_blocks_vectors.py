#!/usr/bin/env python3
"""Exercise the actual archive blocks helper using the common ABI harness."""
import argparse
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "runner"))
sys.path.insert(0, str(ROOT / "tests" / "generator"))
from check_bls_fp_neg_standard_vectors import globalize
from check_bls_fp2_mul_standard_vectors import TARGETS
from poly1305_blocks import vectors


def literal(data):
    return "{" + ", ".join(f"0x{word:016x}ULL" for word, in struct.iter_unpack("<Q", data)) + "}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    cases = list(vectors())
    maximum = max(len(data) for _, data, _, _ in cases)
    with TemporaryDirectory(prefix="poly1305-blocks-abi-") as temporary:
        directory = Path(temporary)
        rows = "\n".join(
            f"    {{{literal(state)}, {len(data)}, {pad}, {literal(residue)}, "
            + "{" + (", ".join(f"0x{byte:02x}" for byte in data) or "0") + "}},"
            for state, data, pad, residue in cases
        )
        (directory / "poly1305_blocks_cases.h").write_text(
            f"#define MAX_MESSAGE {maximum}\nstatic const struct {{u64 state[8], count, pad, want[3]; unsigned char data[MAX_MESSAGE];}} cases[] = {{\n{rows}\n}};\n")
        for profile, isa, march, _, triple, _, runner in TARGETS:
            stack = {"x86_64": 80, "arm64": 16, "riscv64": 32}[isa]
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", args.build / profile.removesuffix("-sha") / archive, "chacha20.o"])
            obj = directory / "chacha20.o"
            obj.write_bytes(globalize(raw, b"crypto_poly1305_blocks"))
            exe = directory / "abi-probe"
            tools = ROOT / "tests" / "runner"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(directory), "-DSTACK_BYTES=" + str(stack),
                "-I" + str(ROOT / "platform" / "linux"),
                str(tools / "poly1305_blocks_abi.c"), str(tools / f"abi_{isa}.s"), str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            print(f"{profile}: {len(cases)} block absorption cases, two boundary patterns, {stack} stack bytes")


if __name__ == "__main__":
    main()
