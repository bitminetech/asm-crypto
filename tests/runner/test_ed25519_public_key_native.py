#!/usr/bin/env python3
"""Check Ed25519 public-key derivation against OpenSSL with the direct ABI harness."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

sys.path.insert(0, str(Path(__file__).resolve().parent))

from test_ed25519_expand_native import vectors

ROOT = Path(__file__).resolve().parents[2]
TARGETS = (
    ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 1424),
    ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64", "-cpu", "max"), 1504),
    ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 1664),
)

PROGRAM = r"""
#include <stdint.h>

extern uint64_t crypto_ed25519_public_key(const void *, void *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_record;
extern void abi_call(abi_record *);
#include "vectors.inc"

void *memset(void *dst, int value, __SIZE_TYPE__ count) {
    volatile unsigned char *bytes = dst;
    for (__SIZE_TYPE__ i = 0; i < count; ++i) bytes[i] = (unsigned char)value;
    return dst;
}

static long exit_status(void) {
    for (unsigned index = 0; index < sizeof cases / sizeof cases[0]; ++index) {
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            _Alignas(16) unsigned char input[64], output[64];
            unsigned input_offset = 8 + 8 * ((index + pattern) & 1);
            unsigned output_offset = 32 - input_offset;
            unsigned char guard = pattern ? 0xa5 : 0x5a;
            for (unsigned i = 0; i < sizeof input; ++i) input[i] = 0x39;
            for (unsigned i = 0; i < sizeof output; ++i) output[i] = guard;
            for (unsigned i = 0; i < 32; ++i) input[input_offset + i] = cases[index][i];
            abi_record call = {
                .fn = (uintptr_t)crypto_ed25519_public_key,
                .arg = {(uintptr_t)(input + input_offset), (uintptr_t)(output + output_offset)},
                .paint = 4096,
            };
            abi_call(&call);
            if (call.status) return 1;
            if (call.fault) return 2;
            if (call.stack > STACK) return 3;
            for (unsigned i = 0; i < sizeof input; ++i) {
                unsigned char expected = i >= input_offset && i < input_offset + 32
                    ? cases[index][i - input_offset] : 0x39;
                if (input[i] != expected) return 4;
            }
            for (unsigned i = 0; i < sizeof output; ++i) {
                unsigned char expected = i >= output_offset && i < output_offset + 32
                    ? cases[index][32 + i - output_offset] : guard;
                if (output[i] != expected) return 5;
            }
        }
    }
    return 0;
}

__attribute__((noreturn, used)) static void test(void) {
    long status = exit_status();
#if defined(__x86_64__)
    __asm__ volatile ("syscall" : : "a"(60L), "D"(status) : "rcx", "r11", "memory");
#elif defined(__aarch64__)
    register long result __asm__("x0") = status;
    register long number __asm__("x8") = 93;
    __asm__ volatile ("svc #0" : : "r"(result), "r"(number) : "memory");
#elif defined(__riscv)
    register long result __asm__("a0") = status;
    register long number __asm__("a7") = 93;
    __asm__ volatile ("ecall" : : "r"(result), "r"(number) : "memory");
#endif
    __builtin_unreachable();
}

__attribute__((naked, noreturn)) void _start(void) {
#if defined(__x86_64__)
    __asm__ volatile ("call test");
#elif defined(__aarch64__)
    __asm__ volatile ("bl test");
#elif defined(__riscv)
    __asm__ volatile ("call test");
#endif
}
"""

FAILURES = {
    1: "nonzero return status", 2: "ABI register or flag clobber", 3: "stack allocation exceeded",
    4: "seed or input guard modified", 5: "incorrect public key or output guard modified",
}


def main():
    seeds = list(vectors())
    with TemporaryDirectory(prefix="asm-ed25519-public-key-native-") as work:
        work = Path(work)
        rows = []
        for seed in seeds:
            key = Ed25519PrivateKey.from_private_bytes(seed).public_key().public_bytes_raw()
            rows.append("{" + ",".join(map(str, seed + key)) + "}")
        work.joinpath("vectors.inc").write_text(
            "static const unsigned char cases[][64] = {\n" + ",\n".join(rows) + "\n};\n"
        )
        source = work / "test.c"
        binary = work / "test"
        source.write_text(PROGRAM)
        for isa, triple, flags, emulator, stack in TARGETS:
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for variant in variants:
                archive = ROOT / "build" / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                subprocess.run(["clang", f"--target={triple}", *flags, "-O2", "-Wall", "-Wextra",
                                "-Werror", "-static", "-nostdlib", "-ffreestanding", "-fuse-ld=lld",
                                f"-DSTACK={stack}", source, "-I", ROOT / "platform/linux",
                                ROOT / f"tests/runner/abi_{isa}.s", archive, "-o", binary], check=True)
                profile = f"linux-{isa}{variant}"
                result = subprocess.run([*emulator, binary])
                if result.returncode:
                    reason = FAILURES.get(result.returncode, f"exit status {result.returncode}")
                    raise RuntimeError(f"{profile}: {reason}")
                print(f"{profile}: PASS {len(seeds)} seeds with two guarded output patterns; stack ≤ {stack}",
                      flush=True)


if __name__ == "__main__":
    main()
