#!/usr/bin/env python3
"""Exercise the private-key expansion ABI, digest, guard bytes and stack."""

import hashlib
import random
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from test_ed25519_fe_freeze_standard_native import globalize_elf_symbol

ROOT = Path(__file__).resolve().parents[2]
SYMBOL = "crypto_ed25519_expand"
TARGETS = (
    ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 1168),
    ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64", "-cpu", "max"), 1216),
    ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 1360),
)

PROGRAM = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t crypto_ed25519_expand(const void *, void *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_record;
extern void abi_call(abi_record *);

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    FILE *file = fopen(argv[1], "rb");
    if (!file) return 2;
    unsigned count = 0;
    uint64_t peak = 0;
    unsigned char seed[32], digest[64];
    while (fread(seed, 1, sizeof seed, file) == sizeof seed) {
        if (fread(digest, 1, sizeof digest, file) != sizeof digest) return 3;
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            _Alignas(16) unsigned char input[80], before[80], output[112], expected[112];
            unsigned offset = 8 + 8 * ((count + pattern) & 1);
            memset(input, 0x39, sizeof input);
            memset(output, pattern ? 0xa5 : 0x5a, sizeof output);
            memcpy(input + offset, seed, sizeof seed);
            memcpy(before, input, sizeof before);
            memcpy(expected, output, sizeof expected);
            memcpy(expected + offset, digest, sizeof digest);
            abi_record call = {
                .fn = (uintptr_t)crypto_ed25519_expand,
                .arg = {(uintptr_t)(input + offset), (uintptr_t)(output + offset)},
                .paint = 4096,
            };
            abi_call(&call);
            if (call.stack > peak) peak = call.stack;
            if (call.status || call.fault || call.stack > STACK ||
                memcmp(input, before, sizeof input) || memcmp(output, expected, sizeof output)) {
                fprintf(stderr, "case %u pattern %u status %llu ABI %llx stack %llu\n", count,
                        pattern, (unsigned long long)call.status, (unsigned long long)call.fault,
                        (unsigned long long)call.stack);
                return 4;
            }
        }
        ++count;
    }
    if (ferror(file) || count != CASES) return 5;
    fclose(file);
    printf("PASS %u seeds with two output patterns, peak stack %llu/%u bytes\n",
           count, (unsigned long long)peak, STACK);
    return 0;
}
"""


def vectors():
    yield bytes(32)
    yield bytes([255] * 32)
    yield bytes(range(32))
    yield bytes(reversed(range(32)))
    yield bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
    for bit in range(256):
        yield (1 << bit).to_bytes(32, "little")
    rng = random.Random(0xED25519)
    for _ in range(1024):
        yield rng.randbytes(32)


def expected(seed):
    digest = bytearray(hashlib.sha512(seed).digest())
    digest[0] &= 248
    digest[31] = (digest[31] & 127) | 64
    return digest


def main():
    seeds = list(vectors())
    with TemporaryDirectory(prefix="ed25519-expand-") as work:
        tmp = Path(work)
        data = tmp / "vectors.bin"
        with data.open("wb") as stream:
            for seed in seeds:
                stream.write(seed)
                stream.write(expected(seed))
        source = tmp / "test.c"
        binary = tmp / "test"
        obj = tmp / "ed25519.o"
        for isa, triple, flags, emulator, stack in TARGETS:
            source.write_text(PROGRAM.replace("STACK", str(stack)).replace("CASES", str(len(seeds))))
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for variant in variants:
                archive = ROOT / "build" / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                subprocess.run(["llvm-ar", "x", archive, obj.name], cwd=tmp, check=True)
                globalize_elf_symbol(obj, SYMBOL)
                subprocess.run(["clang", f"--target={triple}", *flags, "-O2", "-Wall", "-Wextra",
                                "-Werror", "-static", "-fuse-ld=lld", source,
                                "-I", ROOT / "platform/linux", ROOT / f"tests/runner/abi_{isa}.s",
                                obj, archive, "-o", binary], check=True)
                print(f"linux-{isa}{variant}", flush=True)
                subprocess.run([*emulator, binary, data], check=True)


if __name__ == "__main__":
    main()
