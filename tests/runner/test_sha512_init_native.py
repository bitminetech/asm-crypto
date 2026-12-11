#!/usr/bin/env python3
"""Exercise linked SHA-512 initialization on five Linux profiles."""
from pathlib import Path
from subprocess import check_call
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]


def source(stack):
    return r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_sha512_init(void *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
static const uint64_t initial[9] = {
    UINT64_C(0x6a09e667f3bcc908), UINT64_C(0xbb67ae8584caa73b),
    UINT64_C(0x3c6ef372fe94f82b), UINT64_C(0xa54ff53a5f1d36f1),
    UINT64_C(0x510e527fade682d1), UINT64_C(0x9b05688c2b3e6c1f),
    UINT64_C(0x1f83d9abfb41bd6b), UINT64_C(0x5be0cd19137e2179), 0
};

int main(void) {
    uint32_t rng = 0x414d5343;
    for (unsigned trial = 0; trial < 512; ++trial) {
        _Alignas(16) unsigned char memory[224], before[224];
        unsigned offset = trial % 2 ? 8 : 16;
        for (size_t i = 0; i < sizeof(memory); ++i) {
            rng ^= rng << 13;
            rng ^= rng >> 17;
            rng ^= rng << 5;
            memory[i] = trial < 2 ? (unsigned char)(255 * trial) : (unsigned char)rng;
        }
        memcpy(before, memory, sizeof(memory));
        abi_ctx call = {0};
        call.fn = (uintptr_t)crypto_sha512_init;
        call.arg[0] = (uintptr_t)(memory + offset);
        call.paint = 8192;
        abi_call(&call);
        if (call.status || call.fault || call.stack != STACK ||
            memcmp(memory + offset, initial, sizeof(initial)) ||
            memcmp(memory, before, offset) ||
            memcmp(memory + offset + sizeof(initial), before + offset + sizeof(initial),
                   sizeof(memory) - offset - sizeof(initial))) {
            fprintf(stderr, "case %u, status=%llu fault=%llx stack=%llu\n", trial,
                    (unsigned long long)call.status, (unsigned long long)call.fault,
                    (unsigned long long)call.stack);
            return 1;
        }
    }
    puts("PASS 512 direct SHA-512 init cases, 72-byte write extent, ABI and stack bound");
    return 0;
}
'''.replace("STACK", str(stack))


def main():
    targets = (
        ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 8),
        ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 0),
        ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 0),
    )
    with TemporaryDirectory() as scratch:
        path = Path(scratch)
        run = path / "direct"
        c = path / "direct.c"
        for isa, target, flags, emulator, stack in targets:
            c.write_text(source(stack))
            for variant in ("", "-sha") if isa != "riscv64" else ("",):
                print(f"linux-{isa}{variant}", flush=True)
                archive = ROOT / "build" / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                check_call(["clang", f"--target={target}", *flags, "-O2", "-Werror", "-static",
                            "-fuse-ld=lld", c, ROOT / "tests/runner" / f"abi_{isa}.s",
                            "-I" + str(ROOT / "platform/linux"), archive, "-o", run])
                check_call([*emulator, run])


if __name__ == "__main__":
    main()
