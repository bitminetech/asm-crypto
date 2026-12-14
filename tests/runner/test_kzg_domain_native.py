#!/usr/bin/env python3
"""Check the complete 4096-element domain and its local core ABI on Linux."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_x25519_add_native import ROOT, TARGETS, globalize_elf_symbol

LEAF = "crypto_kzg_domain"
ORDER = 4096
WIDTH = 32
MODULUS = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
UPSTREAM_MONTGOMERY_SHA256 = "2b8bde3b16d8ee05b045e7f764dd3315208bd5dc96c2f4762de4e1ce428bcb1b"
STACK = {"x86_64": 400, "arm64": 464, "riscv64": 592}

HARNESS = r"""
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t crypto_kzg_domain(uint8_t *);
struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
};
extern void abi_call(struct abi_ctx *);

enum { bytes = 4096 * 32, padding = 8 };

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    static uint8_t expected[bytes];
    FILE *input = fopen(argv[1], "rb");
    if (!input || fread(expected, 1, sizeof expected, input) != sizeof expected ||
        fgetc(input) != EOF || fclose(input))
        return 2;
    const size_t page = sysconf(_SC_PAGESIZE);
    const size_t extent = ((bytes + padding + page - 1) / page) * page;
    uint8_t *const map = mmap(NULL, extent + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED || mprotect(map + page, extent, PROT_READ | PROT_WRITE))
        return 2;
    for (unsigned run = 0; run < 2; ++run) {
        const uint8_t fill = run ? 0xa5 : 0xff;
        uint8_t *const data = map + page + (run ? 0 : extent - bytes);
        uint8_t *const guard = data + (run ? bytes : -padding);
        memset(data, fill, bytes);
        memset(guard, fill, padding);
        struct abi_ctx call = {.fn = (uintptr_t)crypto_kzg_domain, .arg = {(uintptr_t)data}, .paint = 4096};
        abi_call(&call);
        const uint8_t snapshot[padding] = {fill, fill, fill, fill, fill, fill, fill, fill};
        if (call.status || call.fault || !call.stack || call.stack > STACK_BOUND ||
            memcmp(data, expected, bytes) || memcmp(guard, snapshot, padding)) {
            fprintf(stderr, "domain run %u status=%llu ABI=%llx stack=%llu\n", run,
                    (unsigned long long)call.status, (unsigned long long)call.fault,
                    (unsigned long long)call.stack);
            return 1;
        }
    }
    if (munmap(map, extent + 2 * page))
        return 2;
    puts("PASS all 4096 domain entries with both output fills, guards, and ABI");
    return 0;
}
"""


def check_expected(expected):
    data = expected.read_bytes()
    if len(data) != ORDER * WIDTH or hashlib.sha256(data).hexdigest() != UPSTREAM_MONTGOMERY_SHA256:
        raise ValueError("incorrect pinned Lean domain vector file")
    root = pow(7, (MODULUS - 1) // ORDER, MODULUS)
    inverse_radix = pow(2**256, -1, MODULUS)
    for i in range(ORDER):
        word = int.from_bytes(data[WIDTH * i:WIDTH * (i + 1)], "little")
        reverse = int(f"{i:012b}"[::-1], 2)
        if word >= MODULUS or word * inverse_radix % MODULUS != pow(root, reverse, MODULUS):
            raise ValueError(f"noncanonical or incorrectly decoded EthLib row {i}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected", type=Path, required=True)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--vectors", type=Path, help="also run the production KZG vectors")
    args = parser.parse_args()
    check_expected(args.expected)

    def check_isa(isa):
        target, flags, emulator, _ = TARGETS[isa]
        output = bytearray()
        for variant in ("",) if isa == "riscv64" else ("", "-sha"):
            output.extend(f"linux-{isa}{variant}\n".encode())
            directory = args.build / f"linux-{isa}"
            archive = directory / f"libasm-crypto{variant}.a"
            member = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
            with TemporaryDirectory() as scratch:
                scratch = Path(scratch)
                obj = scratch / member
                content = subprocess.check_output(["llvm-ar", "p", archive, member])
                if content != (directory / member).read_bytes():
                    raise ValueError(f"{archive}: linked archive member differs from production object")
                obj.write_bytes(content)
                globalize_elf_symbol(obj, LEAF)
                c = scratch / "direct.c"
                c.write_text(HARNESS.replace("STACK_BOUND", str(STACK[isa])))
                binary = scratch / "direct"
                subprocess.run(["clang", f"--target={target}", *flags, "-O2", "-Wall", "-Wextra", "-Werror",
                                "-static", "-fuse-ld=lld", c, ROOT / "tests/runner" / f"abi_{isa}.s",
                                "-I" + str(ROOT / "platform/linux"), obj, archive, "-o", binary], check=True)
                output.extend(subprocess.check_output([*emulator, binary, args.expected]))
            if args.vectors:
                output.extend(subprocess.check_output([
                    *emulator, directory / f"runner{variant}", args.vectors,
                    "kzg-generated.bin", "kzg-official.bin",
                ]))
        return output

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, TARGETS):
            sys.stdout.buffer.write(results)


if __name__ == "__main__":
    main()
