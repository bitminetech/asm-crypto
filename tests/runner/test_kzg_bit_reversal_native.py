#!/usr/bin/env python3
"""Test the actual Linux KZG bit-reversal leaf under the core ABI."""

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_x25519_add_native import ROOT, TARGETS, globalize_elf_symbol

LEAF = "crypto_kzg_bit_reversal"
HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t crypto_kzg_bit_reversal(uint8_t *, const uint64_t *, const uint64_t *);
struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
};
extern void abi_call(struct abi_ctx *);

static const uint64_t orders[] = {2, 4, 8, 16, 64, 128, 1024, 4096, 8192, UINT64_C(1) << 63};
static const uint64_t strides[] = {0, 16, 32, 48, 144, 256};

static size_t reversed(size_t order, size_t index) {
    size_t result = 0;
    for (size_t bit = 1; bit < order; bit *= 2)
        result = 2 * result + !!(index & bit);
    return result;
}

int main(void) {
    unsigned passed = 0;
    for (size_t i = 0; i < sizeof orders / sizeof orders[0]; ++i) {
        for (size_t j = 0; j < sizeof strides / sizeof strides[0]; ++j) {
            uint64_t n[3] = {UINT64_MAX, orders[i], 7};
            uint64_t size[3] = {3, strides[j], UINT64_MAX};
            uint64_t expected_n[3], expected_size[3];
            memcpy(expected_n, n, sizeof n);
            memcpy(expected_size, size, sizeof size);
            if (n[1] > 8192 && size[1] != 0)
                continue;
            const size_t bytes = n[1] * size[1];
            const size_t extent = bytes + 16;
            uint8_t *const state = malloc(extent);
            uint8_t *const expected = malloc(extent);
            if (!state || !expected)
                return 2;
            uint32_t seed = 0x177cedb9u ^ (unsigned)(i + 100 * j);
            for (size_t b = 0; b < extent; ++b) {
                seed = seed * 1664525u + 1013904223u;
                state[b] = (uint8_t)(seed >> 24);
            }
            memcpy(expected, state, extent);
            if (size[1] != 0)
                for (size_t k = 0; k < n[1]; ++k)
                    memcpy(expected + 8 + k * size[1], state + 8 + reversed(n[1], k) * size[1], size[1]);
            struct abi_ctx call = {
                .fn = (uintptr_t)crypto_kzg_bit_reversal,
                .arg = {size[1] == 0 ? 0 : (uintptr_t)(state + 8),
                        (uintptr_t)(n + 1), (uintptr_t)(size + 1)},
                .paint = 4096,
            };
            abi_call(&call);
            if (call.status || call.fault || call.stack > STACK_MAX ||
                memcmp(state, expected, extent) || memcmp(n, expected_n, sizeof n) ||
                memcmp(size, expected_size, sizeof size)) {
                fprintf(stderr, "n=%llu size=%llu status=%llu ABI=%llx stack=%llu\n",
                        (unsigned long long)n[1], (unsigned long long)size[1],
                        (unsigned long long)call.status, (unsigned long long)call.fault,
                        (unsigned long long)call.stack);
                return 1;
            }
            free(state);
            free(expected);
            ++passed;
        }
    }
    printf("PASS %u direct KZG bit-reversal vectors, guards, and ABI\n", passed);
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
                source.write_text(HARNESS.replace("STACK_MAX", "64" if isa == "x86_64" else "0"))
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
