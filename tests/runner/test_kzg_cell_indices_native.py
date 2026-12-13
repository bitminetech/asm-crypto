#!/usr/bin/env python3
"""Exercise the private leaf on five Linux profiles with read-only page guards and ABI checks."""

import argparse
from pathlib import Path
from subprocess import check_call, check_output
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_fp_canonical_standard_native import globalize_elf_symbol

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_check_cell_indices"

SOURCE = r"""
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t crypto_kzg_check_cell_indices(const uint64_t *, const uint64_t *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

static int invoke(const uint64_t *indices, const uint64_t *count, uint64_t expected) {
    abi_ctx call = {0};
    call.fn = (uintptr_t)crypto_kzg_check_cell_indices;
    call.arg[0] = (uintptr_t)indices;
    call.arg[1] = (uintptr_t)count;
    call.paint = 64;
    abi_call(&call);
    if (call.fault || call.status != expected || call.stack != STACK_BYTES) {
        fprintf(stderr, "n=%llu expected=%llu status=%llu abi=%llx stack=%llu\n",
            (unsigned long long)*count, (unsigned long long)expected,
            (unsigned long long)call.status, (unsigned long long)call.fault,
            (unsigned long long)call.stack);
        return 1;
    }
    return 0;
}

int main(void) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *mapping = mmap(NULL, 4 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED || page < 4096) return 1;
    uint64_t *count = (uint64_t *)(mapping + page) - 1;
    uint64_t *end = (uint64_t *)(mapping + 3 * page);
    unsigned cases = 0;
    static const uint64_t rejected[] = {128, 129, UINT32_MAX, UINT64_C(1) << 63, UINT64_MAX};
    if (mprotect(mapping, page, PROT_READ | PROT_WRITE) ||
        mprotect(mapping + 2 * page, page, PROT_READ | PROT_WRITE)) return 1;

    for (unsigned n = 0; n <= 129; ++n) {
        *count = n;
        uint64_t *indices = end - n;
        for (unsigned k = 0; k < n; ++k) indices[k] = k % 128;
        if (mprotect(mapping, page, PROT_READ) || mprotect(mapping + 2 * page, page, PROT_READ)) return 1;
        if (invoke(indices, count, 0)) return 1;
        ++cases;
        if (mprotect(mapping, page, PROT_READ | PROT_WRITE) ||
            mprotect(mapping + 2 * page, page, PROT_READ | PROT_WRITE)) return 1;
        if (!n) continue;
        const unsigned positions[] = {0, n / 2, n - 1};
        for (unsigned j = 0; j < sizeof(positions) / sizeof(positions[0]); ++j) {
            const unsigned k = positions[j];
            for (unsigned i = 0; i < sizeof(rejected) / sizeof(rejected[0]); ++i) {
                indices[k] = rejected[i];
                if (mprotect(mapping, page, PROT_READ) ||
                    mprotect(mapping + 2 * page, page, PROT_READ)) return 1;
                if (invoke(indices, count, 16)) return 1;
                ++cases;
                if (mprotect(mapping, page, PROT_READ | PROT_WRITE) ||
                    mprotect(mapping + 2 * page, page, PROT_READ | PROT_WRITE)) return 1;
            }
            indices[k] = k % 128;
        }
    }

    uint64_t *shared = end - 4;
    const uint64_t overlap[] = {4, 127, 1, 0};
    memcpy(shared, overlap, sizeof(overlap));
    if (mprotect(mapping + 2 * page, page, PROT_READ) || invoke(shared, shared, 0)) return 1;
    ++cases;
    if (mprotect(mapping + 2 * page, page, PROT_READ | PROT_WRITE)) return 1;
    shared[0] = 128;
    shared = end - 128;
    /* The count lies inside the same read-only index region. */
    if (mprotect(mapping + 2 * page, page, PROT_READ) || invoke(shared, end - 4, 16)) return 1;
    ++cases;
    if (munmap(mapping, 4 * page)) return 1;
    printf("PASS %u direct KZG cell-index vectors, page guards and ABI\n", cases);
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    profiles = (
        ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 8),
        ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 0),
        ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 0),
    )
    with TemporaryDirectory() as scratch:
        path = Path(scratch)
        obj, binary, source = (path / name for name in ("member.o", "direct", "direct.c"))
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
                check_call([*emulator, binary])


if __name__ == "__main__":
    main()
