#!/usr/bin/env python3
"""Check streaming state, update branches, ABI and stack across Linux profiles."""

import argparse
import ctypes as c
import ctypes.util
from pathlib import Path
import random
import struct
from subprocess import check_call
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
TARGETS = (
    ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 768),
    ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 752),
    ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 864),
)

C_SOURCE = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void crypto_sha512_update(void);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    FILE *fp = fopen(argv[1], "rb");
    uint64_t cases;
    if (!fp || fread(&cases, sizeof cases, 1, fp) != 1) return 2;
    uint64_t max_stack = 0;
    for (uint64_t i = 0; i < cases; ++i) {
        _Alignas(16) unsigned char state[232], expected_state[232], input[1072], expected_input[1072];
        uint64_t extent;
        memset(state, 0xac, sizeof state);
        memset(input, 0x64, sizeof input);
        memcpy(expected_state, state, sizeof state);
        if (fread(state + 16, 200, 1, fp) != 1 ||
            fread(expected_state + 16, 200, 1, fp) != 1 ||
            fread(&extent, sizeof extent, 1, fp) != 1 ||
            extent < 24 || extent > sizeof input - 32 ||
            fread(input + 16, extent, 1, fp) != 1) return 3;
        memcpy(expected_input, input, sizeof input);
        abi_ctx call = {0};
        call.fn = (uintptr_t)crypto_sha512_update;
        call.arg[0] = (uintptr_t)(state + 16);
        call.arg[1] = (uintptr_t)(input + 16);
        call.paint = 8192;
        abi_call(&call);
        if (call.status || call.fault || call.stack > STACK ||
            memcmp(state, expected_state, sizeof state) || memcmp(input, expected_input, sizeof input)) {
            fprintf(stderr, "case %llu status=%llu fault=%llx stack=%llu\n",
                    (unsigned long long)i, (unsigned long long)call.status,
                    (unsigned long long)call.fault, (unsigned long long)call.stack);
            return 4;
        }
        if (call.stack > max_stack) max_stack = call.stack;
    }
    if (fgetc(fp) != EOF || max_stack == 0) return 5;
    fclose(fp);
    printf("PASS %llu SHA-512 update cases, ABI and stack %llu <= %d bytes\n",
           (unsigned long long)cases, (unsigned long long)max_stack, STACK);
    return 0;
}
"""


class OpenSSLState(c.Structure):
    _fields_ = [("h", c.c_uint64 * 8), ("low", c.c_uint64), ("high", c.c_uint64),
                ("buffer", c.c_uint64 * 16), ("used", c.c_uint), ("digest_size", c.c_uint)]


def cases():
    pairs = set()
    for fill in range(128):
        need = 128 - fill
        for length in (0, 1, 7, 8, 127, 128, 129, 255, 256, 257, 511, 512,
                       need - 1, need, need + 1, need + 127, need + 128, need + 129,
                       need + 255, need + 256, need + 257):
            for base in (0, 128, 1 << 63, (1 << 64) - 1024):
                pairs.add((base + fill, length))
        end = (1 << 64) - 128 + fill
        pairs.add((end, 0))
        pairs.add((end, (1 << 64) - 1 - end))
    return sorted(pairs)


def expected_buffer(raw, fill, message):
    """Track actual writes to the state buffer, including preserved unused bytes."""
    tail = bytearray(raw)
    copied = 0
    if fill:
        copied = min(len(message), 128 - fill)
        tail[fill:fill + copied] = message[:copied]
        if fill + copied < 128:
            return tail
    full_end = copied + 128 * ((len(message) - copied) // 128)
    if copied % 8 and full_end > copied:
        tail[:] = message[full_end - 128:full_end]
    tail[:len(message) - full_end] = message[full_end:]
    return tail


def write_vectors(path):
    transform = c.CDLL(c.util.find_library("crypto")).SHA512_Transform
    transform.argtypes = [c.POINTER(OpenSSLState), c.c_void_p]
    transform.restype = None
    rng = random.Random(512)
    pairs = cases()
    with path.open("wb") as out:
        out.write(struct.pack("<Q", len(pairs)))
        for count, size in pairs:
            words = tuple(rng.getrandbits(64) for _ in range(8))
            raw = rng.randbytes(128)
            message = rng.randbytes(size)
            fill = count % 128
            pending = raw[:fill] + message
            state = OpenSSLState()
            state.h[:] = words
            for start in range(0, len(pending) - len(pending) % 128, 128):
                block = c.create_string_buffer(pending[start:start + 128], 128)
                transform(c.byref(state), c.byref(block))
            buffer = expected_buffer(raw, fill, message)
            used = (count + size) % 128
            assert buffer[:used] == pending[len(pending) - used:]
            offset = rng.choice((24, 32, 88))
            extent = offset + size + rng.choice((0, 11, 31))
            header = struct.pack("<3Q", extent, offset, size)
            descriptor = header + rng.randbytes(offset - 24) + message + rng.randbytes(extent - offset - size)
            out.write(struct.pack("<9Q", *words, count) + raw)
            out.write(struct.pack("<9Q", *state.h, count + size) + buffer)
            out.write(struct.pack("<Q", extent) + descriptor)


def main():
    with TemporaryDirectory() as scratch:
        path = Path(scratch)
        run = path / "direct"
        harness = path / "direct.c"
        vectors = path / "update.bin"
        write_vectors(vectors)
        for isa, target, flags, emulator, stack in TARGETS:
            harness.write_text(C_SOURCE.replace("STACK", str(stack)))
            for variant in ("", "-sha") if isa != "riscv64" else ("",):
                print(f"linux-{isa}{variant}", flush=True)
                archive = ROOT / "build" / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                check_call(["clang", f"--target={target}", *flags, "-O2", "-Werror", "-static",
                            "-fuse-ld=lld", harness, ROOT / "tests/runner" / f"abi_{isa}.s",
                            "-I" + str(ROOT / "platform/linux"), archive, "-o", run])
                check_call([*emulator, run, vectors])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vectors-only", type=Path)
    options = parser.parse_args()
    if options.vectors_only:
        write_vectors(options.vectors_only)
    else:
        main()
