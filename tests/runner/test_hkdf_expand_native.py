#!/usr/bin/env python3
"""Test HKDF expand ABI, capacity failures, scratch bytes and output guards."""

import argparse
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_hmac_key_native import ARM64_PLATFORM_PROBE, ROOT, TARGETS

C_SOURCE = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t crypto_hkdf_expand(const void *, const void *, const void *, void *, void *);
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
    for (unsigned trial = 0; trial < 1020; ++trial) {
        _Alignas(16) unsigned char key[1200], info[1200], scratch[1264], okm[8250];
        _Alignas(8) uint64_t size;
        unsigned char key_before[1200], info_before[1200], want_scratch[1264], want_okm[8250];
        uint64_t header[9];
        unsigned shift = 8 + 8 * (trial & 1);
        memset(key, 0xb1 ^ trial, sizeof key);
        memset(info, 0x8f ^ trial, sizeof info);
        memset(scratch, 0x47 ^ trial, sizeof scratch);
        memset(okm, 0xa3 ^ trial, sizeof okm);
        if (fread(header, sizeof header, 1, fp) != 1 ||
            header[0] > sizeof key - shift || header[1] < 24 || header[1] > header[0] ||
            header[2] > header[0] - header[1] ||
            header[3] > sizeof info - shift || header[4] < 24 || header[4] > header[3] ||
            header[5] > header[3] - header[4] ||
            header[7] < 8 || header[7] > sizeof scratch - shift ||
            header[8] < 8 || header[8] > sizeof okm - shift ||
            fread(key + shift + header[1], 1, header[2], fp) != header[2] ||
            fread(info + shift + header[4], 1, header[5], fp) != header[5]) return 3;
        size = header[6];
        memcpy(key + shift, header, 24);
        memcpy(info + shift, header + 3, 24);
        memcpy(scratch + shift, header + 7, 8);
        memcpy(okm + shift, header + 8, 8);
        memcpy(key_before, key, sizeof key);
        memcpy(info_before, info, sizeof info);
        memcpy(want_scratch, scratch, sizeof scratch);
        memcpy(want_okm, okm, sizeof okm);
        uint64_t status = size > 8160 ? 2 : header[7] < 129 + header[5] || header[8] < 24 + size;
        if (status == 0) {
            uint64_t output[] = {24, size};
            uint64_t inner[] = {header[7] - 8, size > 32 ? 24 : 56, (size > 32 ? 97 : 65) + header[5]};
            memcpy(want_okm + shift + 8, output, 16);
            memcpy(want_scratch + shift + 8, inner, size ? 24 : 8);
            if (fread(want_okm + shift + 24, 1, size, fp) != size) return 3;
            if (size) {
                if (fread(want_scratch + shift + 8 + inner[1], 1, inner[2], fp) != inner[2]) return 3;
            } else {
                memcpy(want_scratch + shift + 128, info + shift + header[4], header[5]);
            }
        }
        abi_ctx call = {0};
        call.fn = (uintptr_t)crypto_hkdf_expand;
        call.arg[0] = (uintptr_t)(key + shift);
        call.arg[1] = (uintptr_t)(info + shift);
        call.arg[2] = (uintptr_t)&size;
        call.arg[3] = (uintptr_t)(scratch + shift);
        call.arg[4] = (uintptr_t)(okm + shift);
        call.paint = 8192;
#ifdef __aarch64__
        abi_call_arm64_platform(&call, trial);
#else
        abi_call(&call);
#endif
        if (call.stack > peak) peak = call.stack;
        if (call.status != status || call.fault || call.stack > STACK_BUDGET || size != header[6] ||
            memcmp(key, key_before, sizeof key) || memcmp(info, info_before, sizeof info) ||
            memcmp(okm, want_okm, sizeof okm) || memcmp(scratch, want_scratch, sizeof scratch)) {
            fprintf(stderr, "case %u key=%llu info=%llu length=%llu status=%llu fault=%llx stack=%llu\n",
                    trial, (unsigned long long)header[2], (unsigned long long)header[5],
                    (unsigned long long)size, (unsigned long long)call.status,
                    (unsigned long long)call.fault, (unsigned long long)call.stack);
            return 4;
        }
    }
    if (fgetc(fp) != EOF || peak != STACK_BUDGET) {
        fprintf(stderr, "expected stack peak %u, saw %llu\n", STACK_BUDGET, (unsigned long long)peak);
        return 5;
    }
    fclose(fp);
    puts("PASS 1020 HKDF expand ABI, status, scratch and OKM cases");
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=ROOT)
    args = parser.parse_args()
    root = args.source_root.resolve()
    with TemporaryDirectory(prefix="hkdf-expand-native-") as scratch:
        directory = Path(scratch)
        source = directory / "direct.c"
        arm_probe = directory / "arm-platform.s"
        arm_probe.write_text(ARM64_PLATFORM_PROBE)
        binary = directory / "direct"
        vectors = directory / "cases.bin"
        run([sys.executable, "-I", ROOT / "tests/generator/hkdf_expand_native_vectors.py", vectors], check=True)
        for isa, triple, flags, emulator, baseline_sha_stack in TARGETS:
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for variant in variants:
                sha_stack = {"x86_64": 144, "arm64": 128}[isa] if variant else baseline_sha_stack
                local_stack = {"x86_64": 336, "arm64": 400, "riscv64": 432}[isa]
                stack = local_stack + sha_stack + 16
                source.write_text(f"#define STACK_BUDGET {stack}\n" + C_SOURCE)
                print(f"linux-{isa}{variant}", flush=True)
                archive = args.build / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                platform_probe = [arm_probe] if isa == "arm64" else []
                run(["clang", f"--target={triple}", *flags, "-O2", "-Werror", "-static", "-fuse-ld=lld",
                     source, root / "tests/runner" / f"abi_{isa}.s", *platform_probe,
                     "-I" + str(root / "platform/linux"), archive, "-o", binary], check=True)
                run([*emulator, binary, vectors], check=True)


if __name__ == "__main__":
    main()
