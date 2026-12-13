#!/usr/bin/env python3
"""Exercise the actual archive ChaCha20 XOR function using the common ABI harness."""
import argparse
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "runner"))
sys.path.insert(0, str(ROOT / "tests" / "generator"))
from check_bls_fp2_mul_standard_vectors import TARGETS
from check_bls_fp_neg_standard_vectors import globalize
from chacha20_xor import MAX_BYTES, vectors


def literal(data):
    return "{" + (", ".join(f"0x{byte:02x}" for byte in data) or "0") + "}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    cases = list(vectors(args.build))
    with TemporaryDirectory(prefix="chacha20-xor-abi-") as temporary:
        directory = Path(temporary)
        rows = "\n".join(f"    {{{', '.join(map(literal, case))}, {len(case[-1])}}}," for case in cases)
        (directory / "chacha20_xor_cases.h").write_text(
            f"#define MAX_BYTES {MAX_BYTES}\n"
            "static const struct { unsigned char key[32], counter[4], nonce[12], source[MAX_BYTES], target[MAX_BYTES]; unsigned length; }"
            f" cases[] = {{\n{rows}\n}};\n")
        for profile, isa, march, _, triple, _, runner in TARGETS:
            stack = {"x86_64": 136, "arm64": 208, "riscv64": 272}[isa]
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", args.build / profile.removesuffix("-sha") / archive, "chacha20.o"])
            obj = directory / "chacha20.o"
            obj.write_bytes(globalize(raw, b"crypto_chacha20_xor"))
            exe = directory / "abi-probe"
            tools = ROOT / "tests" / "runner"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(directory), "-DSTACK_BYTES=" + str(stack),
                "-I" + str(ROOT / "platform" / "linux"),
                str(tools / "chacha20_xor_abi.c"), str(tools / f"abi_{isa}.s"), str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            print(f"{profile}: {len(cases)} ChaCha20 XOR cases, two boundary patterns, {stack} stack bytes")


if __name__ == "__main__":
    main()
