#!/usr/bin/env python3
"""Exercise the linked HMAC finish helper with native ABI and buffer checks."""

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

extern uint64_t test_hmac_finish(const void *, const void *, void *);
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
        _Alignas(16) unsigned char inner[1200], inner_before[1200];
        _Alignas(16) unsigned char key[96], key_before[96], mac[64], want[64];
        memset(inner, 0xcc, sizeof inner);
        memset(key, trial ^ 0x6d, sizeof key);
        memset(want, trial ^ 0x3c, sizeof want);
        memcpy(mac, want, sizeof want);
        unsigned shift = 8 + 8 * (trial & 1);
        uint64_t header[3];
        if (fread(header, sizeof header, 1, fp) != 1 ||
            header[0] > sizeof inner - shift ||
            header[1] < sizeof header || header[1] > header[0] ||
            header[2] > header[0] - header[1] ||
            fread(inner + shift + header[1], 1, header[2], fp) != header[2] ||
            fread(key + shift, 64, 1, fp) != 1 ||
            fread(want + shift, 32, 1, fp) != 1) return 3;
        memcpy(inner + shift, header, sizeof header);
        memcpy(inner_before, inner, sizeof inner_before);
        memcpy(key_before, key, sizeof key_before);
        abi_ctx call = {0};
        call.fn = (uintptr_t)test_hmac_finish;
        call.arg[0] = (uintptr_t)(inner + shift);
        call.arg[1] = (uintptr_t)(key + shift);
        call.arg[2] = (uintptr_t)(mac + shift);
        call.paint = 8192;
#ifdef __aarch64__
        abi_call_arm64_platform(&call, trial);
#else
        abi_call(&call);
#endif
        if (call.stack > peak) peak = call.stack;
        if (call.status || call.fault || call.stack > STACK ||
            memcmp(inner, inner_before, sizeof inner) ||
            memcmp(key, key_before, sizeof key) || memcmp(mac, want, sizeof mac)) {
            fprintf(stderr, "case %u count=%llu status=%llu fault=%llx stack=%llu\n",
                    trial, (unsigned long long)header[2], (unsigned long long)call.status,
                    (unsigned long long)call.fault, (unsigned long long)call.stack);
            return 4;
        }
    }
    if (fgetc(fp) != EOF || peak != STACK) {
        fprintf(stderr, "expected stack peak %u, saw %llu\n", STACK, (unsigned long long)peak);
        return 5;
    }
    fclose(fp);
    puts("PASS 6150 HMAC finish ABI, guard and MAC cases within STACK stack bytes");
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=ROOT)
    args = parser.parse_args()
    root = args.source_root.resolve()
    with TemporaryDirectory(prefix="hmac-finish-native-") as scratch:
        directory = Path(scratch)
        source = directory / "direct.c"
        assembly = directory / "hmac.s"
        obj = directory / "hmac.o"
        arm_probe = directory / "arm-platform.s"
        arm_probe.write_text(ARM64_PLATFORM_PROBE)
        binary = directory / "direct"
        vectors = directory / "cases.bin"
        run([sys.executable, "-I", ROOT / "tests/generator/hmac_finish_native_vectors.py", vectors], check=True)
        for isa, triple, flags, emulator, baseline_sha_stack in TARGETS:
            hmac = root / "asm/core" / isa / "hmac.s"
            assembly.write_text(hmac.read_text() +
                                "\n.global test_hmac_finish\n.set test_hmac_finish, crypto_hmac_finish\n")
            run(["clang", f"--target={triple}", *flags, "-I" + str(root / "include"),
                 "-I" + str(root / "platform/linux"), "-c", assembly, "-o", obj], check=True)
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for variant in variants:
                sha_stack = {"x86_64": 144, "arm64": 128}[isa] if variant else baseline_sha_stack
                stack = {"x86_64": 192, "arm64": 224, "riscv64": 240}[isa] + sha_stack
                source.write_text(C_SOURCE.replace("STACK", str(stack)))
                print(f"linux-{isa}{variant}", flush=True)
                archive = args.build / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                platform_probe = [arm_probe] if isa == "arm64" else []
                run(["clang", f"--target={triple}", *flags, "-O2", "-Werror", "-static", "-fuse-ld=lld",
                     source, root / "tests/runner" / f"abi_{isa}.s", *platform_probe, "-I" + str(root / "platform/linux"), obj, archive,
                     "-o", binary], check=True)
                run([*emulator, binary, vectors], check=True)


if __name__ == "__main__":
    main()
