#!/usr/bin/env python3
"""Exercise the SHA-512 compressor leaf against OpenSSL-generated vectors."""

from pathlib import Path
from subprocess import check_call, check_output
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
TARGETS = (
    ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 704),
    ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 640),
    ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 752),
)

C_SOURCE = r"""
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern void crypto_sha512(void);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    FILE *fp = fopen(argv[1], "rb");
    uint64_t cases;
    if (!fp || fread(&cases, sizeof cases, 1, fp) != 1) return 2;
    const size_t page = sysconf(_SC_PAGESIZE);
    unsigned char *data = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint64_t *count = mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    unsigned char *state = mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (data == MAP_FAILED || count == MAP_FAILED || state == MAP_FAILED ||
        mprotect(data + page, page, PROT_NONE)) return 3;
    unsigned maximum = 0;
    for (uint64_t i = 0; i < cases; ++i) {
        size_t offset = i % 2 ? 24 : 32;
        uint64_t *h = (uint64_t *)(state + offset);
        unsigned char want[128];
        if (mprotect(count, page, PROT_READ | PROT_WRITE) ||
            mprotect(state, page, PROT_READ | PROT_WRITE) ||
            mprotect(data, page, PROT_READ | PROT_WRITE)) return 4;
        memset(state, 0x6e, sizeof want);
        memcpy(want, state, sizeof want);
        if (fread(count, sizeof *count, 1, fp) != 1 || *count > page / 128 ||
            fread(h, 64, 1, fp) != 1) return 5;
        const uint64_t blocks = *count;
        const size_t len = 128 * blocks;
        unsigned char *input = data + page - len;
        if (fread(input, 1, len, fp) != len || fread(want + offset, 64, 1, fp) != 1) return 6;
        if (mprotect(count, page, PROT_READ) || mprotect(data, page, PROT_READ) ||
            (!blocks && mprotect(state, page, PROT_READ))) return 7;
        abi_ctx call = {0};
        call.fn = (uintptr_t)crypto_sha512 + BLOCK_OFFSET;
        call.arg[0] = (uintptr_t)h;
        call.arg[1] = (uintptr_t)input;
        call.arg[2] = (uintptr_t)count;
        call.paint = 8192;
        abi_call(&call);
        if (call.status || call.fault || call.stack > STACK || *count != blocks ||
            memcmp(state, want, sizeof want)) {
            fprintf(stderr, "case %llu, blocks=%llu, status=%llu, fault=%llx, stack=%llu\n",
                    (unsigned long long)i, (unsigned long long)blocks, (unsigned long long)call.status,
                    (unsigned long long)call.fault, (unsigned long long)call.stack);
            return 8;
        }
        if (call.stack > maximum) maximum = call.stack;
    }
    if (fgetc(fp) != EOF) return 9;
    fclose(fp);
    printf("PASS %llu direct SHA-512 compression cases, ABI and stack usage %u <= %d bytes\n",
           (unsigned long long)cases, maximum, STACK);
    return 0;
}
"""


def main():
    with TemporaryDirectory() as scratch:
        path = Path(scratch)
        run = path / "direct"
        harness = path / "direct.c"
        vectors = path / "blocks.bin"
        obj = path / "sha512.o"
        check_call([sys.executable, "-I", ROOT / "tests/runner/generate_sha512_block_vectors.py", vectors])
        for isa, target, flags, emulator, stack in TARGETS:
            for variant in ("", "-sha") if isa != "riscv64" else ("",):
                print(f"linux-{isa}{variant}", flush=True)
                archive = ROOT / "build" / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                with obj.open("wb") as output:
                    check_call(["llvm-ar", "p", archive, "sha512.o"], stdout=output)
                def link(offset):
                    harness.write_text(C_SOURCE.replace("STACK", str(stack)).replace("BLOCK_OFFSET", str(offset)))
                    check_call(["clang", f"--target={target}", *flags, "-O2", "-Werror", "-static",
                                "-fuse-ld=lld", harness, ROOT / "tests/runner" / f"abi_{isa}.s",
                                "-I" + str(ROOT / "platform/linux"), obj, "-o", run])

                def linked_offset():
                    symbols = {}
                    for row in check_output(["llvm-nm", run], text=True).splitlines():
                        fields = row.split()
                        if len(fields) == 3 and fields[2] in {"crypto_sha512", "crypto_sha512_blocks"}:
                            symbols[fields[2]] = int(fields[0], 16)
                    return symbols["crypto_sha512_blocks"] - symbols["crypto_sha512"]

                # Resolve the private target in the linked image, after alignment and relaxation.
                link(0)
                offset = linked_offset()
                link(offset)
                if linked_offset() != offset:
                    raise ValueError(f"{isa}{variant}: compressor entry moved after final link")
                check_call([*emulator, run, vectors])


if __name__ == "__main__":
    main()
