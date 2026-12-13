#!/usr/bin/env python3
"""Exercise the actual archive emitter using the common ABI harness."""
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
from poly1305_emit import vectors


def literal(data):
    return "{" + ", ".join(f"0x{word:016x}ULL" for word, in struct.iter_unpack("<Q", data)) + "}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    cases = list(vectors())
    with TemporaryDirectory(prefix="poly1305-emit-abi-") as temporary:
        directory = Path(temporary)
        rows = "\n".join(f"    {{{literal(state)}, {literal(tag)}}}," for state, tag in cases)
        (directory / "poly1305_emit_cases.h").write_text(
            f"static const struct {{u64 state[8], want[2];}} cases[] = {{\n{rows}\n}};\n")
        for profile, isa, march, _, triple, _, runner in TARGETS:
            stack = 8 if isa == "x86_64" else 0
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", args.build / profile.removesuffix("-sha") / archive, "chacha20.o"])
            obj = directory / "chacha20.o"
            obj.write_bytes(globalize(raw, b"crypto_poly1305_emit"))
            exe = directory / "abi-probe"
            tools = ROOT / "tests" / "runner"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(directory), "-DSTACK_BYTES=" + str(stack),
                "-I" + str(ROOT / "platform" / "linux"),
                str(tools / "poly1305_emit_abi.c"), str(tools / f"abi_{isa}.s"), str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            print(f"{profile}: {len(cases)} emission cases, two initial tag patterns, {stack} stack bytes")


if __name__ == "__main__":
    main()
