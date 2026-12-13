#!/usr/bin/env python3
"""Exercise the actual archive mac helper using the common ABI harness."""
import argparse
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "runner"))
sys.path.insert(0, str(ROOT / "tests" / "generator"))
from check_bls_fp2_mul_standard_vectors import TARGETS
from poly1305_mac import vectors


def literal(data):
    return "{" + (", ".join(f"0x{byte:02x}" for byte in data) or "0") + "}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    cases = list(vectors())
    maximum = max(len(data) for _, data, _ in cases)
    with TemporaryDirectory(prefix="poly1305-mac-abi-") as temporary:
        directory = Path(temporary)
        rows = "\n".join(
            f"    {{{literal(key)}, {len(data)}, {literal(data)}, {literal(expected)}}},"
            for key, data, expected in cases
        )
        (directory / "poly1305_mac_cases.h").write_text(
            f"#define MAX_MESSAGE {maximum}\nstatic const struct {{unsigned char key[32]; u64 count; "
            f"unsigned char data[MAX_MESSAGE], expected[16];}} cases[] = {{\n{rows}\n}};\n")
        for profile, isa, march, _, triple, _, runner in TARGETS:
            stack = {"x86_64": 240, "arm64": 208, "riscv64": 240}[isa]
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", args.build / profile.removesuffix("-sha") / archive, "chacha20.o"])
            obj = directory / "chacha20.o"
            obj.write_bytes(raw)
            exe = directory / "abi-probe"
            tools = ROOT / "tests" / "runner"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(directory), "-DSTACK_BYTES=" + str(stack),
                "-I" + str(ROOT / "platform" / "linux"),
                str(tools / "poly1305_mac_abi.c"), str(tools / f"abi_{isa}.s"), str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            print(f"{profile}: {len(cases)} MAC cases, two boundary patterns, {stack} stack bytes")


if __name__ == "__main__":
    main()
