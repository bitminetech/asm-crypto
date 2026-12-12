#!/usr/bin/env python3
"""Test direct RFC 8032 point decoding and rollback through the native ABI harness."""

import argparse
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from test_ed25519_fe_freeze_standard_native import globalize_elf_symbol
from test_ed25519_point_add_native import P, TARGETS, words

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "generator"))
from ed25519_point_decode import cases

ROOT = Path(__file__).resolve().parents[2]
POINT_DECODE = "crypto_ed25519_point_decode"
# The x86 abi_call paint starts above the eight-byte return-address slot.
STACK = {"x86_64": 656, "arm64": 704, "riscv64": 736}


PROGRAM = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t crypto_ed25519_point_decode(const uint64_t *, uint64_t *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_record;
extern void abi_call(abi_record *);

static const uint64_t prime[4] = PRIME;
static const struct { uint64_t encoding[4], expected[16]; uint64_t status; } cases[] = { CASES };

static void reduce(uint64_t *value) {
    for (int round = 0; round < 2; ++round) {
        uint64_t remainder[4], borrow = 0;
        for (int j = 0; j < 4; ++j) {
            uint64_t subtrahend = prime[j] + borrow;
            remainder[j] = value[j] - subtrahend;
            borrow = value[j] < prime[j] || (borrow && value[j] == prime[j]);
        }
        if (!borrow)
            memcpy(value, remainder, sizeof remainder);
    }
}

int main(void) {
    uint64_t max_stack = 0;
    for (unsigned i = 0; i < sizeof(cases)/sizeof(cases[0]); ++i) {
        uint64_t first[16];
        for (unsigned pat = 0; pat < 2; ++pat) {
            uint64_t encoding[4], output[18];
            memset(output, pat ? 0xa5 : 0x5a, sizeof output);
            const uint64_t sentinel = output[0];
            memcpy(encoding, cases[i].encoding, sizeof encoding);
            abi_record call = {
                .fn = (uintptr_t)crypto_ed25519_point_decode,
                .arg = {(uintptr_t)encoding, (uintptr_t)(output + 1)},
                .paint = 1024,
            };
            abi_call(&call);
            if (call.stack > max_stack)
                max_stack = call.stack;
            if (call.status != cases[i].status || call.fault || call.stack > STACK ||
                memcmp(encoding, cases[i].encoding, sizeof encoding) ||
                output[0] != sentinel || output[17] != sentinel) {
                fprintf(stderr, "decode vector %u, pattern %u, status %llu, ABI %llx, stack %llu\n",
                        i, pat, (unsigned long long)call.status, (unsigned long long)call.fault,
                        (unsigned long long)call.stack);
                return 1;
            }
            if (call.status) {
                for (unsigned j = 1; j < 17; ++j) {
                    if (output[j] != sentinel) {
                        fprintf(stderr, "decode vector %u modified rejected output\n", i);
                        return 1;
                    }
                }
            } else {
                if (pat && memcmp(first, output + 1, sizeof first)) {
                    fprintf(stderr, "decode vector %u depends on the previous output\n", i);
                    return 1;
                }
                memcpy(first, output + 1, sizeof first);
                reduce(output + 13);
                if (memcmp(output + 1, cases[i].expected, sizeof first)) {
                    fprintf(stderr, "decode vector %u has incorrect extended coordinates\n", i);
                    return 1;
                }
            }
        }
    }
    printf("PASS %zu direct point decodings with two output patterns, stack %llu/%d bytes\n",
           sizeof(cases)/sizeof(cases[0]), (unsigned long long)max_stack, STACK);
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--isa", choices=TARGETS, default="x86_64")
    args = parser.parse_args()
    source = PROGRAM.replace("PRIME", words((P,))).replace("STACK", str(STACK[args.isa])).replace(
        "CASES", ",\n".join(f"{{{words((encoding,))},{words(point)},{status}}}" for encoding, point, status in cases()))
    target, march, emulator = TARGETS[args.isa]
    with TemporaryDirectory(prefix="ed25519-point-decode-") as working:
        temp = Path(working)
        (temp / "test.c").write_text(source)
        variants = [""] if args.isa == "riscv64" else ["", "-sha"]
        for suffix in variants:
            archive = (args.build / f"linux-{args.isa}" / f"libasm-crypto{suffix}.a").resolve()
            subprocess.run(["llvm-ar", "x", str(archive), "ed25519.o"], cwd=temp, check=True)
            globalize_elf_symbol(temp / "ed25519.o", POINT_DECODE)
            subprocess.run(["clang", f"--target={target}", march, "-O2", "-Wall", "-Wextra",
                            "-Werror", "-static", "-fuse-ld=lld", "test.c",
                            "-I", str(ROOT / "platform/linux"),
                            str(ROOT / f"tests/runner/abi_{args.isa}.s"),
                            "ed25519.o", str(archive), "-o", "test"], cwd=temp, check=True)
            print(f"linux-{args.isa}{suffix}", flush=True)
            subprocess.run([*emulator, "./test"], cwd=temp, check=True)


if __name__ == "__main__":
    main()
