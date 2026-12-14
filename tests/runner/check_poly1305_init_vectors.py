#!/usr/bin/env python3
"""Exercise the actual archive initializer using the common ABI harness."""
import argparse
import struct
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "runner"))
sys.path.insert(0, str(ROOT / "tests" / "generator"))
from check_bls_fp_neg_standard_vectors import globalize
from check_bls_fp2_mul_standard_vectors import TARGETS
from poly1305_init import vectors


def literal(data):
    return "{" + ", ".join(f"0x{word:016x}ULL" for word, in struct.iter_unpack("<Q", data)) + "}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    cases = list(vectors())
    with TemporaryDirectory(prefix="poly1305-init-abi-") as temporary:
        directory = Path(temporary)
        rows = "\n".join(f"    {{{literal(key)}, {literal(state)}}}," for key, state in cases)
        (directory / "poly1305_init_cases.h").write_text(
            f"static const struct {{u64 key[4], want[8];}} cases[] = {{\n{rows}\n}};\n")

        def check(target):
            profile, isa, march, _, triple, _, runner = target
            work = directory / profile
            work.mkdir()
            stack = 8 if isa == "x86_64" else 0
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", args.build / profile.removesuffix("-sha") / archive, "chacha20.o"])
            obj = work / "chacha20.o"
            obj.write_bytes(globalize(raw, b"crypto_poly1305_init"))
            exe = work / "abi-probe"
            tools = ROOT / "tests" / "runner"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(directory), "-DSTACK_BYTES=" + str(stack),
                "-I" + str(ROOT / "platform" / "linux"),
                str(tools / "poly1305_init_abi.c"), str(tools / f"abi_{isa}.s"), str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {len(cases)} initialization cases, two initial state patterns, {stack} stack bytes"

        with ThreadPoolExecutor(max_workers=3) as pool:
            futures = {t[0]: pool.submit(check, t) for t in (*TARGETS[::2], *TARGETS[1::2])}
            for profile, *_ in TARGETS:
                print(futures[profile].result())


if __name__ == "__main__":
    main()
