#!/usr/bin/env python3
"""Exercise the linked Ed25519 hash ABI, streaming boundaries and stack."""

import hashlib
import random
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from test_ed25519_fe_freeze_standard_native import globalize_elf_symbol

ROOT = Path(__file__).resolve().parents[2]
SYMBOL = "crypto_ed25519_hash"
TARGETS = (
    ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 1104),
    ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64", "-cpu", "max"), 1088),
    ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 1280),
)

PROGRAM = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t crypto_ed25519_hash(const void *, const uint64_t *, const void *, void *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_record;
extern void abi_call(abi_record *);

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    FILE *file = fopen(argv[1], "rb");
    if (!file) return 2;
    uint64_t lengths[4], peak = 0;
    unsigned cases = 0;
    while (fread(lengths, sizeof lengths[0], 4, file) == 4) {
        uint64_t prefix_length = lengths[0], count = lengths[1];
        uint64_t offset = lengths[2], size = lengths[3];
        _Alignas(16) unsigned char prefix[80], input[4352], output[96], expected[96];
        unsigned char saved_prefix[80], saved_input[4352], digest[64];
        if ((prefix_length != 32 && prefix_length != 64) ||
            offset < 24 || size > sizeof input || offset + count > size) return 3;
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            unsigned out_offset = 8 + 8 * pattern;
            memset(prefix, pattern ? 0xc3 : 0x39, sizeof prefix);
            memset(input, pattern ? 0x7c : 0x6b, sizeof input);
            memset(output, pattern ? 0xa5 : 0x5a, sizeof output);
            memcpy(input, &size, sizeof size);
            memcpy(input + 8, &offset, sizeof offset);
            memcpy(input + 16, &count, sizeof count);
            if (fread(prefix + 8, 1, prefix_length, file) != prefix_length ||
                fread(input + offset, 1, count, file) != count ||
                fread(digest, 1, sizeof digest, file) != sizeof digest) return 4;
            memcpy(saved_prefix, prefix, sizeof prefix);
            memcpy(saved_input, input, sizeof input);
            memcpy(expected, output, sizeof expected);
            memcpy(expected + out_offset, digest, sizeof digest);
            uint64_t len_arg = prefix_length;
            abi_record call = {
                .fn = (uintptr_t)crypto_ed25519_hash,
                .arg = {(uintptr_t)(prefix + 8), (uintptr_t)&len_arg, (uintptr_t)input,
                        (uintptr_t)(output + out_offset)},
                .paint = 4096,
            };
            abi_call(&call);
            if (call.stack > peak) peak = call.stack;
            if (call.status || call.fault || call.stack > STACK || len_arg != prefix_length ||
                memcmp(prefix, saved_prefix, sizeof prefix) ||
                memcmp(input, saved_input, sizeof input) ||
                memcmp(output, expected, sizeof output)) {
                fprintf(stderr, "case %u pattern %u status %llu ABI %llx stack %llu\n",
                        cases, pattern, (unsigned long long)call.status,
                        (unsigned long long)call.fault, (unsigned long long)call.stack);
                return 5;
            }
        }
        ++cases;
    }
    if (ferror(file) || cases != CASES) return 6;
    fclose(file);
    printf("PASS %u inputs with two buffer patterns, peak stack %llu/%u bytes\n",
           cases, (unsigned long long)peak, STACK);
    return 0;
}
"""


def vectors():
    rng = random.Random(0xED25519)
    data = rng.randbytes(4096)
    for length in (32, 64):
        prefix = rng.randbytes(length)
        for count in (*range(260), 383, 384, 385, 511, 512, 513, 1023, 1024, 1025, 4096):
            yield prefix, data[:count], (24, 32, 64, 128)[count % 4], 31 * (count % 5)
    seed = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
    public = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
    encoded_r = bytes.fromhex("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155")
    yield hashlib.sha512(seed).digest()[32:], b"", 24, 0
    yield encoded_r + public, b"", 64, 216


def main():
    cases = list(vectors())
    with TemporaryDirectory(prefix="ed25519-hash-") as work:
        tmp = Path(work)
        data = tmp / "vectors.bin"
        with data.open("wb") as stream:
            for prefix, payload, offset, padding in cases:
                stream.write(struct.pack("<4Q", len(prefix), len(payload), offset, offset + len(payload) + padding))
                record = prefix + payload + hashlib.sha512(prefix + payload).digest()
                stream.write(record * 2)
        source = tmp / "test.c"
        binary = tmp / "test"
        obj = tmp / "ed25519.o"
        for isa, triple, flags, emulator, stack in TARGETS:
            source.write_text(PROGRAM.replace("STACK", str(stack)).replace("CASES", str(len(cases))))
            for variant in (("",) if isa == "riscv64" else ("", "-sha")):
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
