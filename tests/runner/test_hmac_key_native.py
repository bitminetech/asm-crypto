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

C_SOURCE = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t test_hmac_key(const void *, void *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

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
        abi_call(&call);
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
    args = parser.parse_args()
    with TemporaryDirectory() as scratch:
        tmp = Path(scratch)
        source = tmp / "direct.c"
        assembly = tmp / "hmac.s"
        obj = tmp / "hmac.o"
        binary = tmp / "direct"
        data = tmp / "cases.bin"
        run([sys.executable, "-I", ROOT / "tests/generator/hmac_key_native_vectors.py", data], check=True)
        for isa, triple, flags, emulator, scalar_stack in TARGETS:
            hmac = ROOT / "asm/core" / isa / "hmac.s"
            assembly.write_text(hmac.read_text() +
                                "\n.global test_hmac_key\n.set test_hmac_key, crypto_hmac_key\n")
            run(["clang", f"--target={triple}", *flags, "-I" + str(ROOT / "include"),
                 "-I" + str(ROOT / "platform/linux"), "-c", assembly, "-o", obj], check=True)
            variants = ("", "-sha") if isa != "riscv64" else ("",)
            for variant in variants:
                callee_stack = {"x86_64": 144, "arm64": 128}[isa] if variant else scalar_stack
                stack = {"x86_64": 64, "arm64": 96, "riscv64": 112}[isa] + callee_stack
                source.write_text(C_SOURCE.replace("STACK", str(stack)))
                print(f"linux-{isa}{variant}", flush=True)
                archive = args.build / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                run(["clang", f"--target={triple}", *flags, "-O2", "-Werror", "-static",
                     "-fuse-ld=lld", source, ROOT / "tests/runner" / f"abi_{isa}.s",
                     "-I" + str(ROOT / "platform/linux"), obj, archive, "-o", binary], check=True)
                run([*emulator, binary, data], check=True)


if __name__ == "__main__":
    main()
