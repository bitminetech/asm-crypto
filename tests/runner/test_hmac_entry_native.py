#!/usr/bin/env python3
"""Test HMAC entry ABI, capacity failures, scratch bytes and output guards."""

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

extern uint64_t crypto_hmac_sha256(const void *, const void *, void *, void *);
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
        _Alignas(16) unsigned char key[1200], message[1200], scratch[1264], mac[64];
        unsigned char key_before[1200], message_before[1200], want_scratch[1264], want_mac[64];
        unsigned char ipad[64], digest[32];
        uint64_t header[7];
        unsigned shift = 8 + 8 * (trial & 1);
        memset(key, 0xb1 ^ trial, sizeof key);
        memset(message, 0x8f ^ trial, sizeof message);
        memset(scratch, 0x47 ^ trial, sizeof scratch);
        memset(mac, 0xa3 ^ trial, sizeof mac);
        if (fread(header, sizeof header, 1, fp) != 1 ||
            header[0] > sizeof key - shift || header[1] < 24 || header[1] > header[0] ||
            header[2] > header[0] - header[1] ||
            header[3] > sizeof message - shift || header[4] < 24 || header[4] > header[3] ||
            header[5] > header[3] - header[4] || header[6] < 8 || header[6] > sizeof scratch - shift ||
            fread(key + shift + header[1], 1, header[2], fp) != header[2] ||
            fread(message + shift + header[4], 1, header[5], fp) != header[5] ||
            fread(ipad, sizeof ipad, 1, fp) != 1 ||
            fread(digest, sizeof digest, 1, fp) != 1) return 3;
        memcpy(key + shift, header, 24);
        memcpy(message + shift, header + 3, 24);
        memcpy(scratch + shift, header + 6, 8);
        memcpy(key_before, key, sizeof key);
        memcpy(message_before, message, sizeof message);
        memcpy(want_scratch, scratch, sizeof scratch);
        memcpy(want_mac, mac, sizeof mac);
        uint64_t short_buffer = header[6] < 96 + header[5];
        if (!short_buffer) {
            uint64_t inner[] = {header[6] - 8, 24, 64 + header[5]};
            memcpy(want_scratch + shift + 8, inner, 24);
            memcpy(want_scratch + shift + 32, ipad, 64);
            memcpy(want_scratch + shift + 96, message + shift + header[4], header[5]);
            memcpy(want_mac + shift, digest, 32);
        }
        abi_ctx call = {0};
        call.fn = (uintptr_t)crypto_hmac_sha256;
        call.arg[0] = (uintptr_t)(key + shift);
        call.arg[1] = (uintptr_t)(message + shift);
        call.arg[2] = (uintptr_t)(scratch + shift);
        call.arg[3] = (uintptr_t)(mac + shift);
        call.paint = 8192;
#ifdef __aarch64__
        abi_call_arm64_platform(&call, trial);
#else
        abi_call(&call);
#endif
        if (call.stack > peak) peak = call.stack;
        if (call.status != short_buffer || call.fault || call.stack > STACK_BUDGET ||
            memcmp(key, key_before, sizeof key) || memcmp(message, message_before, sizeof message) ||
            memcmp(mac, want_mac, sizeof mac) || memcmp(scratch, want_scratch, sizeof scratch)) {
            fprintf(stderr, "case %u key=%llu message=%llu capacity=%llu status=%llu fault=%llx stack=%llu\n",
                    trial, (unsigned long long)header[2], (unsigned long long)header[5],
                    (unsigned long long)header[6], (unsigned long long)call.status,
                    (unsigned long long)call.fault, (unsigned long long)call.stack);
            return 4;
        }
    }
    if (fgetc(fp) != EOF || peak != STACK_BUDGET) {
        fprintf(stderr, "expected stack peak %u, saw %llu\n", STACK_BUDGET, (unsigned long long)peak);
        return 5;
    }
    fclose(fp);
    puts("PASS 6150 HMAC entry ABI, status, scratch and MAC cases");
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=ROOT)
    args = parser.parse_args()
    root = args.source_root.resolve()
    with TemporaryDirectory(prefix="hmac-entry-native-") as scratch:
        directory = Path(scratch)
        source = directory / "direct.c"
        arm_probe = directory / "arm-platform.s"
        arm_probe.write_text(ARM64_PLATFORM_PROBE)
        binary = directory / "direct"
        vectors = directory / "cases.bin"
        run([sys.executable, "-I", ROOT / "tests/generator/hmac_entry_native_vectors.py", vectors], check=True)
        for isa, triple, flags, emulator, baseline_sha_stack in TARGETS:
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for variant in variants:
                sha_stack = {"x86_64": 144, "arm64": 128}[isa] if variant else baseline_sha_stack
                local_stack = {"x86_64": 320, "arm64": 384, "riscv64": 416}[isa]
                stack = local_stack + sha_stack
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
