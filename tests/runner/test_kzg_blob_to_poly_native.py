#!/usr/bin/env python3
"""Test the actual Linux KZG blob parser under the core ABI."""

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_x25519_add_native import ROOT, TARGETS, globalize_elf_symbol

LEAF = "crypto_kzg_blob_to_poly"
HARNESS = r"""
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t crypto_kzg_blob_to_poly(const uint8_t *, const uint64_t *, uint8_t *);
struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
};
extern void abi_call(struct abi_ctx *);

static const uint8_t modulus[32] = {
    0x73, 0xed, 0xa7, 0x53, 0x29, 0x9d, 0x7d, 0x48,
    0x33, 0x39, 0xd8, 0x08, 0x09, 0xa1, 0xd8, 0x05,
    0x53, 0xbd, 0xa4, 0x02, 0xff, 0xfe, 0x5b, 0xfe,
    0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01
};
static const uint8_t one_montgomery[32] = {
    0xfe, 0xff, 0xff, 0xff, 0x01, 0x00, 0x00, 0x00,
    0x02, 0x48, 0x03, 0x00, 0xfa, 0xb7, 0x84, 0x58,
    0xf5, 0x4f, 0xbc, 0xec, 0xef, 0x4f, 0x8c, 0x99,
    0x6f, 0x05, 0xc5, 0xac, 0x59, 0xb1, 0x24, 0x18
};
static const uint8_t minus_one_montgomery[32] = {
    0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff,
    0xfc, 0x13, 0xfb, 0xff, 0x08, 0xec, 0x38, 0xfb,
    0x0f, 0x88, 0xe5, 0x1c, 0x18, 0x88, 0xad, 0x99,
    0xd8, 0x77, 0xd8, 0x7c, 0xf9, 0xf5, 0xc8, 0x5b
};

static uint8_t *guarded(long page, size_t bytes) {
    size_t used = (bytes + page - 1) / page * page;
    uint8_t *p = mmap(NULL, used + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED || (used && mprotect(p + page, used, PROT_READ | PROT_WRITE)))
        exit(2);
    return p + page + used - bytes;
}

int main(void) {
    const uint64_t counts[] = {0, 1, 3, 64, 4096};
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0)
        return 2;
    unsigned passed = 0;
    for (size_t c = 0; c < sizeof counts / sizeof counts[0]; ++c) {
        uint64_t n = counts[c];
        size_t bytes = 32 * n;
        uint64_t *count = (uint64_t *)guarded(page, 8);
        uint8_t *input = guarded(page, bytes);
        uint8_t *output = guarded(page, bytes + 16) + 16;
        uint8_t *expected = calloc(bytes + 16, 1);
        if (!expected)
            return 2;
        *count = n;
        if (mprotect((uint8_t *)(count + 1) - page, page, PROT_READ))
            return 2;
        const uint64_t errors[] = {n, 0, n / 2, n ? n - 1 : 0};
        for (size_t v = 0; v < (n ? 4u : 1u); ++v) {
            uint64_t bad = errors[v];
            for (size_t j = 0; j < bytes + 16; ++j)
                expected[j] = (uint8_t)((j * 149u) ^ (j >> 8) ^ (n << 2) ^ (v * 31u));
            memcpy(output - 16, expected, bytes + 16);
            for (uint64_t i = 0; i < n; ++i) {
                uint8_t *word = input + 32 * i;
                uint8_t *result = expected + 16 + 32 * i;
                memset(word, 0, 32);
                if (i == bad) {
                    memcpy(word, modulus, 32);
                } else if (i % 3 == 1) {
                    word[31] = 1;
                    if (i < bad)
                        memcpy(result, one_montgomery, 32);
                } else if (i % 3 == 2) {
                    memcpy(word, modulus, 32);
                    word[31] -= 1;
                    if (i < bad)
                        memcpy(result, minus_one_montgomery, 32);
                } else if (i < bad) {
                    memset(result, 0, 32);
                }
            }
            size_t input_pages = (bytes + page - 1) / page * page;
            uint8_t *input_base = input + bytes - input_pages;
            if (input_pages && mprotect(input_base, input_pages, PROT_READ))
                return 2;
            struct abi_ctx call = {
                .fn = (uintptr_t)crypto_kzg_blob_to_poly,
                .arg = {(uintptr_t)input, (uintptr_t)count, (uintptr_t)output},
                .paint = 4096,
            };
            abi_call(&call);
            if (call.status != (bad < n ? 10u : 0u) || call.fault ||
                call.stack > STACK_MAX || memcmp(output - 16, expected, bytes + 16)) {
                fprintf(stderr, "n=%llu bad=%llu status=%llu ABI=%llx stack=%llu\n",
                        (unsigned long long)n, (unsigned long long)bad,
                        (unsigned long long)call.status, (unsigned long long)call.fault,
                        (unsigned long long)call.stack);
                return 1;
            }
            if (input_pages && mprotect(input_base, input_pages, PROT_READ | PROT_WRITE))
                return 2;
            ++passed;
        }
        free(expected);
    }
    printf("PASS %u direct KZG blob parser vectors, guards, and ABI\n", passed);
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--vectors", type=Path, help="also run the production KZG vectors")
    args = parser.parse_args()
    for isa, (target, flags, emulator, _) in TARGETS.items():
        profiles = ("",) if isa == "riscv64" else ("", "-sha")
        for profile in profiles:
            name = f"linux-{isa}{profile}"
            directory = args.build / f"linux-{isa}"
            archive = directory / f"libasm-crypto{profile}.a"
            member = "bls12381x.o" if isa == "x86_64" and profile else "bls12381.o"
            with TemporaryDirectory() as tmp:
                tmp = Path(tmp)
                obj = tmp / member
                obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, member]))
                if obj.read_bytes() != (directory / member).read_bytes():
                    raise ValueError(f"{archive}: member differs from the checked object")
                globalize_elf_symbol(obj, LEAF)
                source = tmp / "test.c"
                source.write_text(HARNESS.replace("STACK_MAX", {"x86_64": "208", "arm64": "224", "riscv64": "336"}[isa]))
                binary = tmp / "test"
                abi = ROOT / f"tests/runner/abi_{isa}.s"
                subprocess.run(["clang", f"--target={target}", *flags, "-Werror", "-Wall", "-Wextra",
                                "-O2", "-static", "-fuse-ld=lld", "-I" + str(ROOT / "platform/linux"),
                                source, abi, obj, archive, "-o", binary], check=True)
                print(name, flush=True)
                subprocess.run([*emulator, binary], check=True)
            if args.vectors is not None:
                runner = directory / f"runner{profile}"
                subprocess.run([*emulator, runner, args.vectors,
                                "kzg-generated.bin", "kzg-official.bin"], check=True)


if __name__ == "__main__":
    main()
