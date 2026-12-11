#!/usr/bin/env python3
"""Check the linked point conversion against independent field arithmetic."""
import argparse
import hashlib
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_fp_pow_standard_native import P, RINV, globalize_elf_symbol, limbs

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_bls_g1_affine"
R = pow(2, 384, P)

HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_bls_g1_affine(const uint64_t *, uint64_t *);
struct vector { uint64_t input[18], output[12]; };
static const struct vector vectors[] = { ROWS };
int main(void) {
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        uint64_t input[18], output[14];
        memcpy(input, vectors[i].input, sizeof(input));
        for (size_t slot = 0; slot < 14; ++slot) output[slot] = 0xabcdef1234567890ULL + slot;
        if (crypto_bls_g1_affine(input, output + 1) != 0 ||
            memcmp(input, vectors[i].input, sizeof(input)) ||
            memcmp(output + 1, vectors[i].output, sizeof(vectors[i].output)) ||
            output[0] != 0xabcdef1234567890ULL || output[13] != 0xabcdef123456789dULL) {
            fprintf(stderr, "G1 affine vector %zu failed\n", i);
            return 1;
        }
    }
    printf("PASS %zu direct G1 affine vectors\n", sizeof(vectors) / sizeof(vectors[0]));
    return 0;
}
"""


def expected(x, y, z):
    if z == 0:
        return 0, 0
    inverse = pow(z * RINV % P, -1, P)
    return x * inverse**2 % P, y * inverse**3 % P


def vectors():
    rng = random.Random(0xB15A771)
    points = [(0, 0, 0), (P - 1, P - 1, 0), (P - 1, P - 1, R),
              (P - 1, P - 1, 1), (P - 1, P - 1, P - 1),
              (0, P - 1, P - 1), (P - 1, 0, P - 1)]
    points.extend(tuple(rng.randrange(P) for _ in range(3)) for _ in range(64))
    for point in points:
        yield "{{" + ",".join(map(limbs, point)) + "},{" + ",".join(map(limbs, expected(*point))) + "}}"


def run(build, isa):
    profiles = [("libasm-crypto.a", "bls12381.o")]
    if isa == "x86_64":
        profiles.append(("libasm-crypto-sha.a", "bls12381x.o"))
    elif isa == "arm64":
        profiles.append(("libasm-crypto-sha.a", "bls12381.o"))
    targets = {"arm64": ("aarch64-linux-gnu", "armv8-a", "qemu-aarch64"),
               "riscv64": ("riscv64-linux-gnu", "rv64gc", "qemu-riscv64")}
    with TemporaryDirectory(prefix="bls-g1-affine-") as scratch:
        temp = Path(scratch)
        (temp / "test.c").write_text(HARNESS.replace("ROWS", ",\n".join(vectors())))
        for profile, member in profiles:
            archive = (build / f"linux-{isa}" / profile).resolve()
            print(isa, profile, "sha256=" + hashlib.sha256(archive.read_bytes()).hexdigest(), flush=True)
            subprocess.run(["ar", "x", str(archive), member], cwd=temp, check=True)
            if isa == "x86_64":
                subprocess.run(["objcopy", "--globalize-symbol=" + ENTRY, member], cwd=temp, check=True)
                compiler = ["cc", "-no-pie"]
                emulator = []
            else:
                globalize_elf_symbol(temp / member, ENTRY)
                target, march, qemu = targets[isa]
                compiler = ["clang", "--target=" + target, "-march=" + march, "-static", "-fuse-ld=lld"]
                emulator = [qemu]
            subprocess.run(compiler + ["-Werror", "-O2", "test.c", member, str(archive), "-o", "test"],
                           cwd=temp, check=True)
            subprocess.run(emulator + ["./test"], cwd=temp, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--isa", choices=("x86_64", "arm64", "riscv64"), required=True)
    args = parser.parse_args()
    run(args.build, args.isa)
