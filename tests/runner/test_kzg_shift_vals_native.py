#!/usr/bin/env python3
"""Exercise the private KZG shift on five Linux profiles with read-only page guards and ABI checks."""

import argparse
from pathlib import Path
import random
from subprocess import check_call, check_output
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_fp_canonical_standard_native import globalize_elf_symbol

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_shift_vals"

SOURCE = r"""
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t crypto_kzg_shift_vals(unsigned char *, const uint64_t *, const unsigned char *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

static int exact_read(FILE *f, void *p, size_t bytes) {
    return bytes && fread(p, 1, bytes, f) != bytes;
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    FILE *vectors = fopen(argv[1], "rb");
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *mapping = mmap(NULL, 7 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (!vectors || mapping == MAP_FAILED || page < 4096) return 1;
    uint64_t *count = (uint64_t *)(mapping + page) - 1;
    unsigned char *factor = mapping + 3 * page - 32;
    unsigned char *end = mapping + 6 * page;
    unsigned char expected[8192];
    unsigned cases = 0;
    uint64_t n, overlap;
    while (fread(&n, sizeof n, 1, vectors) == 1) {
        if (n > sizeof expected / 32 ||
            exact_read(vectors, &overlap, sizeof overlap) ||
            mprotect(mapping, page, PROT_READ | PROT_WRITE) ||
            mprotect(mapping + 2 * page, page, PROT_READ | PROT_WRITE) ||
            mprotect(mapping + 4 * page, 2 * page, PROT_READ | PROT_WRITE))
            return 1;
        unsigned char *state = end - n * 32;
        *count = n;
        if (exact_read(vectors, factor, 32) || exact_read(vectors, state, n * 32) ||
            exact_read(vectors, expected, n * 32))
            return 1;
        memset(mapping + 4 * page, 0xa5, state - (mapping + 4 * page));
        if (mprotect(mapping, page, PROT_READ) || mprotect(mapping + 2 * page, page, PROT_READ)) return 1;
        abi_ctx call = {0};
        call.fn = (uintptr_t)crypto_kzg_shift_vals;
        call.arg[0] = (uintptr_t)state;
        call.arg[1] = (uintptr_t)(overlap ? (const uint64_t *)factor : count);
        call.arg[2] = (uintptr_t)factor;
        call.paint = 512;
        abi_call(&call);
        if (call.status || call.fault || call.stack > STACK_BYTES || (n && memcmp(state, expected, n * 32))) {
            fprintf(stderr, "n=%llu status=%llu abi=%llx stack=%llu\n",
                (unsigned long long)n, (unsigned long long)call.status,
                (unsigned long long)call.fault, (unsigned long long)call.stack);
            return 1;
        }
        for (const unsigned char *p = mapping + 4 * page; p < state; ++p)
            if (*p != 0xa5) return 1;
        ++cases;
    }
    if (ferror(vectors) || fclose(vectors) || munmap(mapping, 7 * page)) return 1;
    printf("PASS %u direct KZG shift vectors, page guards and ABI\n", cases);
    return 0;
}
"""


def write_vectors(path):
    modulus = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
    radix = pow(2, 256, modulus)
    inverse_radix = pow(radix, -1, modulus)
    rng = random.Random(314159)
    vectors = bytearray()
    for n in (0, 1, 2, 3, 7, 16, 63, 64, 65, 127, 128, 129, 255):
        for factor, overlap in ((0, False), (radix, False), (modulus - 1, False),
                                (7 * radix % modulus, False), (n, True),
                                (rng.randrange(modulus), False)):
            words = [0, radix, modulus - 1][:n]
            words += [rng.randrange(modulus) for _ in range(n - len(words))]
            result = [word * pow(factor * inverse_radix, i, modulus) % modulus
                      for i, word in enumerate(words)]
            vectors += n.to_bytes(8, "little")
            vectors += int(overlap).to_bytes(8, "little")
            for word in (factor, *words, *result):
                vectors += word.to_bytes(32, "little")
    path.write_bytes(vectors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    profiles = (
        ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 176),
        ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 160),
        ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 256),
    )
    with TemporaryDirectory() as scratch:
        path = Path(scratch)
        obj, binary, source = (path / name for name in ("member.o", "direct", "direct.c"))
        vectors = path / "vectors.bin"
        write_vectors(vectors)
        for isa, target, flags, emulator, stack in profiles:
            source.write_text(SOURCE.replace("STACK_BYTES", str(stack)))
            for variant in ("",) if isa == "riscv64" else ("", "-sha"):
                print("linux-" + isa + variant, flush=True)
                archive = args.build.resolve() / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                member = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
                obj.write_bytes(check_output(["llvm-ar", "p", archive, member]))
                globalize_elf_symbol(obj, LEAF)
                check_call(["clang", f"--target={target}", *flags, "-O2", "-Werror", "-static",
                            "-fuse-ld=lld", source, ROOT / "tests/runner" / f"abi_{isa}.s",
                            "-I" + str(ROOT / "platform/linux"), obj, archive, "-o", binary])
                check_call([*emulator, binary, vectors])


if __name__ == "__main__":
    main()
