#!/usr/bin/env python3
"""Exercise the SHA-512 finalization with arbitrary chaining states, ABI and stack limits."""

from pathlib import Path
from subprocess import check_call
import ctypes as c
import ctypes.util
import random
import struct
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
TARGETS = (
    ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 768),
    ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 736),
    ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 864),
)

C_SOURCE = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void crypto_sha512_final(void);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    FILE *fp = fopen(argv[1], "rb");
    uint64_t cases;
    if (!fp || fread(&cases, sizeof cases, 1, fp) != 1) return 2;
    unsigned max_stack[2] = {0, 0};
    for (uint64_t i = 0; i < cases; ++i) {
        _Alignas(16) unsigned char state[232], output[96], expected_state[232], expected_output[96];
        memset(state, 0xac, sizeof state);
        memset(output, 0x64, sizeof output);
        memcpy(expected_state, state, sizeof state);
        memcpy(expected_output, output, sizeof output);
        if (fread(state + 16, 200, 1, fp) != 1 ||
            fread(expected_state + 16, 200, 1, fp) != 1 ||
            fread(expected_output + 16, 64, 1, fp) != 1) return 3;
        uint64_t count;
        memcpy(&count, state + 80, 8);
        unsigned long_case = count % 128 >= 112;
        abi_ctx call = {0};
        call.fn = (uintptr_t)crypto_sha512_final;
        call.arg[0] = (uintptr_t)(state + 16);
        call.arg[1] = (uintptr_t)(output + 16);
        call.paint = 8192;
        abi_call(&call);
        if (call.status || call.fault || call.stack > STACK ||
            memcmp(state, expected_state, sizeof state) || memcmp(output, expected_output, sizeof output)) {
            fprintf(stderr, "case %llu count=%llu status=%llu fault=%llx stack=%llu\n",
                    (unsigned long long)i, (unsigned long long)count, (unsigned long long)call.status,
                    (unsigned long long)call.fault, (unsigned long long)call.stack);
            return 4;
        }
        if (call.stack > max_stack[long_case]) max_stack[long_case] = call.stack;
    }
    if (fgetc(fp) != EOF || !max_stack[0] || !max_stack[1]) return 5;
    fclose(fp);
    printf("PASS %llu direct SHA-512 finalization cases, ABI and stack %u/%u <= %d bytes\n",
           (unsigned long long)cases, max_stack[0], max_stack[1], STACK);
    return 0;
}
"""

class OpenSSLState(c.Structure):
    _fields_ = [("h", c.c_uint64 * 8), ("low", c.c_uint64), ("high", c.c_uint64),
                ("buffer", c.c_uint64 * 16), ("used", c.c_uint), ("digest_size", c.c_uint)]


def write_vectors(path):
    transform = c.CDLL(c.util.find_library("crypto")).SHA512_Transform
    transform.argtypes = [c.POINTER(OpenSSLState), c.c_void_p]
    transform.restype = None
    rng = random.Random(512)
    counts = sorted({base + tail for base in (0, 128, 384, 1 << 61, (1 << 64) - 128)
                     for tail in range(128)} | {(1 << 61) - 1, (1 << 61) - 16})
    with path.open("wb") as out:
        out.write(struct.pack("<Q", len(counts)))
        for count in counts:
            words = tuple(rng.getrandbits(64) for _ in range(8))
            raw = rng.randbytes(128)
            tail = raw[:count % 128]
            padding = tail + bytes([0x80]) + bytes((111 - count) % 128) + (8 * count).to_bytes(16, "big")
            state = OpenSSLState()
            state.h[:] = words
            for start in range(0, len(padding), 128):
                block = c.create_string_buffer(padding[start:start + 128], 128)
                transform(c.byref(state), c.byref(block))
            out.write(struct.pack("<9Q", *words, count) + raw)
            out.write(struct.pack("<9Q", *state.h, count) + padding[-128:])
            out.write(struct.pack(">8Q", *state.h))


def main():
    with TemporaryDirectory() as scratch:
        path = Path(scratch)
        run = path / "direct"
        harness = path / "direct.c"
        vectors = path / "final.bin"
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
    main()
