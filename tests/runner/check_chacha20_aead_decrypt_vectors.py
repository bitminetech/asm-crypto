#!/usr/bin/env python3
"""Exercise ChaCha20-Poly1305 decryption directly through the common ABI."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "runner"))
sys.path.insert(0, str(ROOT / "tests" / "generator"))
from chacha20_aead_decrypt import vectors
from check_bls_fp2_mul_standard_vectors import TARGETS
from check_chacha20_aead_decrypt_linked_images import STACK


def literal(data):
    return "(const unsigned char *)" + ("\n".join('"' + "".join(f"\\x{b:02x}" for b in data[i:i + 128]) + '"'
                     for i in range(0, len(data), 128)) or '""')


def render(cases):
    rows = "\n".join("    {" + ", ".join(map(literal, case[:5])) +
                     f", {len(case[2])}, {len(case[3])}, {len(case[4])}, {case[5]}" + "}," for case in cases)
    return (
        f"#define MAX_TEXT {max(len(row[2]) for row in cases)}\n"
        f"#define MAX_AAD {max(len(row[3]) for row in cases)}\n"
        "struct test_case { const unsigned char *key, *nonce, *sealed, *aad, *plaintext; unsigned sealed_size, aad_size, plaintext_size, status; };\n"
        f"static const struct test_case cases[] = {{\n{rows}\n}};\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--vectors", type=Path, required=True)
    args = parser.parse_args()
    cases = list(vectors(args.vectors))
    with TemporaryDirectory(prefix="chacha20-aead-decrypt-abi-") as temporary:
        directory = Path(temporary)
        (directory / "chacha20_aead_decrypt_cases.h").write_text(render(cases))
        for profile, isa, march, _, triple, _, runner in TARGETS:
            suffix = "-sha" if profile.endswith("-sha") else ""
            archive = args.build / profile.removesuffix("-sha") / f"libasm-crypto{suffix}.a"
            exe = directory / "abi-probe"
            tools = ROOT / "tests" / "runner"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(directory), "-DSTACK_BYTES=" + str(STACK[isa]),
                "-I" + str(ROOT / "platform" / "linux"), str(tools / "chacha20_aead_decrypt_abi.c"),
                str(tools / f"abi_{isa}.s"), str(archive.resolve()), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            print(f"{profile}: {len(cases)} AEAD decryption vectors, five capacities and two layouts, {STACK[isa]} stack bytes")


if __name__ == "__main__":
    main()
