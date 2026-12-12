#!/usr/bin/env python3
"""Exercise the scalar reduction result, input and output guards, and core ABI."""

import random
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from test_ed25519_fe_freeze_standard_native import globalize_elf_symbol

ROOT = Path(__file__).resolve().parents[2]
SYMBOL = "crypto_ed25519_scalar_reduce"
TARGETS = (
    ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 248),
    ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64", "-cpu", "max"), 224),
    ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 272),
)

PROGRAM = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t crypto_ed25519_scalar_reduce(const void *, void *);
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
    unsigned char input_value[64], residue[32];
    while (fread(input_value, 1, sizeof input_value, file) == sizeof input_value) {
        if (fread(residue, 1, sizeof residue, file) != sizeof residue) return 3;
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            _Alignas(16) unsigned char input[96], before[96], output[64], expected[64];
            unsigned offset = 8 + 8 * ((count + pattern) & 1);
            memset(input, 0x39, sizeof input);
            memset(output, pattern ? 0xa5 : 0x5a, sizeof output);
            memcpy(input + offset, input_value, sizeof input_value);
            memcpy(before, input, sizeof before);
            memcpy(expected, output, sizeof expected);
            memcpy(expected + offset, residue, sizeof residue);
            abi_record call = {
                .fn = (uintptr_t)crypto_ed25519_scalar_reduce,
                .arg = {(uintptr_t)(input + offset), (uintptr_t)(output + offset)},
                .paint = 4096,
            };
#ifdef __aarch64__
            uint64_t saved_fpcr, observed_fpcr;
            __asm__ volatile("mrs %0, fpcr" : "=r"(saved_fpcr));
            const uint64_t modes = UINT64_C(3) << 22;
            const uint64_t fpcr = (saved_fpcr & ~modes) | ((uint64_t)(1 + pattern) << 22);
            __asm__ volatile("msr fpcr, %0" :: "r"(fpcr) : "memory");
#endif
            abi_call(&call);
#ifdef __aarch64__
            __asm__ volatile("mrs %0, fpcr" : "=r"(observed_fpcr));
            __asm__ volatile("msr fpcr, %0" :: "r"(saved_fpcr) : "memory");
            if (observed_fpcr != fpcr) return 6;
#endif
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
    printf("PASS %u reductions with two output patterns, peak stack %llu/%u bytes\n",
           count, (unsigned long long)peak, STACK);
    return 0;
}
"""


ORDER = 2**252 + 27742317777372353535851937790883648493
LIMIT = 2**512


def vectors():
    boundaries = [0, 1, LIMIT - 1]
    for center in (ORDER, 2 * ORDER, 2**256, 2**256 * ORDER, LIMIT // ORDER * ORDER):
        boundaries.extend((center - 1, center, center + 1))
    yield from boundaries
    yield from (1 << bit for bit in range(512))
    rng = random.Random(0xED25519)
    for _ in range(1024):
        yield rng.randrange(LIMIT)



def main():
    values = list(vectors())
    with TemporaryDirectory(prefix="ed25519-scalar-reduce-") as work:
        tmp = Path(work)
        data = tmp / "vectors.bin"
        with data.open("wb") as stream:
            for value in values:
                stream.write(value.to_bytes(64, "little"))
                stream.write((value % ORDER).to_bytes(32, "little"))
        source = tmp / "test.c"
        binary = tmp / "test"
        obj = tmp / "ed25519.o"
        for isa, triple, flags, emulator, stack in TARGETS:
            source.write_text(PROGRAM.replace("STACK", str(stack)).replace("CASES", str(len(values))))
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
