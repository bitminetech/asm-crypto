#!/usr/bin/env python3
"""Test the linked public entry with guarded memory and the core ABI probe."""
from pathlib import Path
from subprocess import check_call
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_key_validate_point_native import cases

ROOT = Path(__file__).resolve().parents[2]


def array(data):
    return "{" + ", ".join(str(x) for x in data) + "}"


def source(stack):
    rows = ",\n".join("  {" + ", ".join((array(key), array((int(status == 0)).to_bytes(8, "little")))) + "}"
                      for key, _, status in cases())
    return r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_bls_key_validate(const void *, void *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
static const struct {
    uint8_t key[48], valid[8];
} vectors[] = {
ROWS
};
int main(void) {
    unsigned passed = 0;
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        for (unsigned fill = 0; fill < 2; ++fill) {
            _Alignas(8) uint8_t key[64], valid[24];
            uint8_t original[sizeof(key)], expected[sizeof(valid)];
            memset(key, 0xa3, sizeof(key));
            memcpy(key + 8, vectors[i].key, 48);
            memcpy(original, key, sizeof(key));
            for (size_t j = 0; j < sizeof(valid); ++j)
                valid[j] = (uint8_t)(j * 97 + (fill ? 31 : 211));
            memcpy(expected, valid, sizeof(valid));
            memcpy(expected + 8, vectors[i].valid, 8);
            abi_ctx call = {0};
            call.fn = (uintptr_t)crypto_bls_key_validate;
            call.arg[0] = (uintptr_t)(key + 8);
            call.arg[1] = (uintptr_t)(valid + 8);
            call.paint = 8192;
            abi_call(&call);
            if (call.status != 0 || call.fault ||
                call.stack == 0 || call.stack > ACCEPT_STACK ||
                memcmp(key, original, sizeof(key)) ||
                memcmp(valid, expected, sizeof(valid))) {
                fprintf(stderr, "case %zu fill %u, status=%llu fault=%llx stack=%llu\n",
                        i, fill, (unsigned long long)call.status,
                        (unsigned long long)call.fault, (unsigned long long)call.stack);
                return 1;
            }
            ++passed;
        }
    }
    printf("PASS %u direct cases, memory, ABI and stack bound\n", passed);
    return 0;
}
""".replace("ROWS", rows).replace("ACCEPT_STACK", str(stack))


def main():
    targets = (
        ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 2720),
        ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 2880),
        ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 3024),
    )
    with TemporaryDirectory() as scratch:
        path = Path(scratch)
        run, c = (path / name for name in ("direct", "direct.c"))
        for isa, target, flags, emulator, stack in targets:
            c.write_text(source(stack))
            for variant in ("", "-sha") if isa != "riscv64" else ("",):
                print(f"linux-{isa}{variant}", flush=True)
                archive = ROOT / "build" / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                check_call(["clang", f"--target={target}", *flags, "-O2", "-Werror", "-static",
                            "-fuse-ld=lld", c, ROOT / "tests/runner" / f"abi_{isa}.s",
                            "-I" + str(ROOT / "platform/linux"), archive, "-o", run])
                check_call([*emulator, run])


if __name__ == "__main__":
    main()
