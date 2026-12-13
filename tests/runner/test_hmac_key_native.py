#!/usr/bin/env python3
"""Exercise the linked RFC 2104 key normalization ABI, stack and guard bytes on five Linux profiles."""

import argparse
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
TARGETS = (
    ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 512),
    ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64", "-cpu", "max"), 416),
    ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 480),
)

ARM64_PLATFORM_PROBE = r"""
.text
.globl abi_call_arm64_platform
abi_call_arm64_platform:
    sub sp, sp, #64
    stp x18, x30, [sp]
    str x0, [sp, #16]
    mrs x9, fpcr
    mrs x10, fpsr
    mrs x11, tpidr_el0
    stp x9, x10, [sp, #24]
    str x11, [sp, #40]
    and x18, x1, #3
    lsl x9, x18, #22
    msr fpcr, x9
    and x10, x1, #1
    lsl x10, x10, #27
    msr fpsr, x10
    movz x18, #0x5a00, lsl #48
    orr x18, x18, x1
    stp x18, x10, [sp, #48]
    bl abi_call
    ldp x12, x13, [sp, #48]
    cmp x18, x12
    cset x14, ne
    mrs x15, fpsr
    cmp x15, x13
    cset x15, ne
    orr x14, x14, x15
    mrs x15, tpidr_el0
    ldr x16, [sp, #40]
    cmp x15, x16
    cset x16, ne
    orr x14, x14, x16
    ldr x0, [sp, #16]
    ldr x9, [x0, #64]
    orr x9, x9, x14, lsl #60
    str x9, [x0, #64]
    ldp x9, x10, [sp, #24]
    msr fpcr, x9
    msr fpsr, x10
    ldp x18, x30, [sp]
    add sp, sp, #64
    ret
.section .note.GNU-stack,"",%progbits
"""

C_SOURCE = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t test_hmac_key(const void *, void *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
#ifdef __aarch64__
extern void abi_call_arm64_platform(abi_ctx *, uint64_t);
#else
extern void abi_call(abi_ctx *);
#endif

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) return 2;
    uint64_t peak = 0;
    for (unsigned trial = 0; trial < 6150; ++trial) {
        _Alignas(16) unsigned char input[1200], before[1200], output[96], want[96];
        memset(input, 0xcc, sizeof input);
        memset(want, 0x3c, sizeof want);
        memcpy(output, want, sizeof want);
        unsigned shift = 8 + 8 * (trial & 1);
        uint64_t hdr[3];
        if (fread(hdr, sizeof hdr, 1, fp) != 1 ||
            hdr[0] > sizeof input - shift ||
            hdr[1] < sizeof hdr || hdr[1] > hdr[0] ||
            hdr[2] > hdr[0] - hdr[1] ||
            fread(input + shift + hdr[1], 1, hdr[2], fp) != hdr[2] ||
            fread(want + shift, 64, 1, fp) != 1) return 3;
        memcpy(input + shift, hdr, sizeof hdr);
        memcpy(before, input, sizeof before);
        abi_ctx call = {0};
        call.fn = (uintptr_t)test_hmac_key;
        call.arg[0] = (uintptr_t)(input + shift);
        call.arg[1] = (uintptr_t)(output + shift);
        call.paint = 8192;
#ifdef __aarch64__
        abi_call_arm64_platform(&call, trial);
#else
        abi_call(&call);
#endif
        if (call.stack > peak) peak = call.stack;
        if (call.status || call.fault || call.stack > STACK ||
            memcmp(input, before, sizeof input) || memcmp(output, want, sizeof want)) {
            fprintf(stderr, "case %u count=%llu status=%llu fault=%llx stack=%llu\n",
                    trial, (unsigned long long)hdr[2], (unsigned long long)call.status,
                    (unsigned long long)call.fault, (unsigned long long)call.stack);
            return 4;
        }
    }
    if (fgetc(fp) != EOF || peak != STACK) return 5;
    fclose(fp);
    puts("PASS 6150 HMAC key ABI, guard and normalization cases within STACK stack bytes");
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=ROOT)
    args = parser.parse_args()
    root = args.source_root.resolve()
    with TemporaryDirectory() as scratch:
        tmp = Path(scratch)
        source = tmp / "direct.c"
        assembly = tmp / "hmac.s"
        obj = tmp / "hmac.o"
        arm_probe = tmp / "arm-platform.s"
        arm_probe.write_text(ARM64_PLATFORM_PROBE)
        binary = tmp / "direct"
        data = tmp / "cases.bin"
        run([sys.executable, "-I", root / "tests/generator/hmac_key_native_vectors.py", data], check=True)
        for isa, triple, flags, emulator, scalar_stack in TARGETS:
            hmac = root / "asm/core" / isa / "hmac.s"
            assembly.write_text(hmac.read_text() +
                                "\n.global test_hmac_key\n.set test_hmac_key, crypto_hmac_key\n")
            run(["clang", f"--target={triple}", *flags, "-I" + str(root / "include"),
                 "-I" + str(root / "platform/linux"), "-c", assembly, "-o", obj], check=True)
            variants = ("", "-sha") if isa != "riscv64" else ("",)
            for variant in variants:
                callee_stack = {"x86_64": 144, "arm64": 128}[isa] if variant else scalar_stack
                stack = {"x86_64": 64, "arm64": 96, "riscv64": 112}[isa] + callee_stack
                source.write_text(C_SOURCE.replace("STACK", str(stack)))
                print(f"linux-{isa}{variant}", flush=True)
                archive = args.build / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                platform_probe = [arm_probe] if isa == "arm64" else []
                run(["clang", f"--target={triple}", *flags, "-O2", "-Werror", "-static",
                     "-fuse-ld=lld", source, root / "tests/runner" / f"abi_{isa}.s",
                     *platform_probe, "-I" + str(root / "platform/linux"), obj, archive, "-o", binary], check=True)
                run([*emulator, binary, data], check=True)


if __name__ == "__main__":
    main()
