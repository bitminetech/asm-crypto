#!/usr/bin/env python3
"""Test the linked private entry with guarded memory and the core ABI probe."""
import argparse
from pathlib import Path
from subprocess import check_call, check_output
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_fp_canonical_standard_native import globalize_elf_symbol
from test_bls_key_validate_point_native import cases as key_validation_cases

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_validate_g1"
P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)

def cases():
    infinity = bytes([0xc0]) + bytes(47)
    one = ((1 << 384) % P).to_bytes(48, "little")
    yield infinity, one + one + bytes(48), 0

    for key, point, status in key_validation_cases():
        if key != infinity:
            yield key, point, status

    # Every tail byte must be checked, from the first byte after the flag to the last.
    # The infinity flag makes every such nonzero tail invalid independent of the bit set.
    for offset in range(1, 48):
        for bit in (1, 0x80):
            key = bytearray(infinity)
            key[offset] = bit
            yield bytes(key), bytes(144), 5

    # Exercise each non-infinity combination of the three flag bits with x = 0.
    # x = 0 with positive or negative y has order three and is never in the prime subgroup.
    for first in (0x00, 0x20, 0x40, 0x60, 0x80, 0xa0, 0xe0):
        yield bytes([first]) + bytes(47), bytes(144), 5


def array(data):
    return "{" + ", ".join(str(x) for x in data) + "}"


def source(stack):
    rows = ",\n".join("  {" + ", ".join((array(key), array(point), str(status))) + "}"
                      for key, point, status in cases())
    return r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_kzg_validate_g1(const void *, void *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
static const struct {
    uint8_t key[48], point[144];
    uint64_t status;
} vectors[] = {
ROWS
};
int main(void) {
    unsigned passed = 0;
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        for (unsigned fill = 0; fill < 2; ++fill) {
            _Alignas(8) uint8_t key[64], point[160];
            uint8_t original[sizeof(key)], expected[sizeof(point)];
            memset(key, 0xa3, sizeof(key));
            memcpy(key + 8, vectors[i].key, 48);
            memcpy(original, key, sizeof(key));
            for (size_t j = 0; j < sizeof(point); ++j)
                point[j] = (uint8_t)(j * 97 + (fill ? 31 : 211));
            memcpy(expected, point, sizeof(point));
            if (!vectors[i].status) memcpy(expected + 8, vectors[i].point, 144);
            abi_ctx call = {0};
            call.fn = (uintptr_t)crypto_kzg_validate_g1;
            call.arg[0] = (uintptr_t)(key + 8);
            call.arg[1] = (uintptr_t)(point + 8);
            call.paint = 8192;
            abi_call(&call);
            if (call.status != vectors[i].status || call.fault ||
                call.stack == 0 || call.stack > ACCEPT_STACK ||
                memcmp(key, original, sizeof(key)) ||
                memcmp(point, expected, sizeof(point))) {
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference-vectors", action="store_true")
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    if args.reference_vectors:
        for key, point, status in cases():
            print(key.hex(), "error" if status else point.hex())
        return
    targets = (
        ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 2576),
        ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 2736),
        ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 2880),
    )
    with TemporaryDirectory() as scratch:
        path = Path(scratch)
        obj, run, c = (path / name for name in ("member.o", "direct", "direct.c"))
        for isa, target, flags, emulator, stack in targets:
            c.write_text(source(stack))
            for variant in ("", "-sha") if isa != "riscv64" else ("",):
                print(f"linux-{isa}{variant}", flush=True)
                archive = args.build.resolve() / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                member = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
                obj.write_bytes(check_output(["llvm-ar", "p", archive, member]))
                globalize_elf_symbol(obj, LEAF)
                check_call(["clang", f"--target={target}", *flags, "-O2", "-Werror", "-static",
                            "-fuse-ld=lld", c, ROOT / "tests/runner" / f"abi_{isa}.s",
                            "-I" + str(ROOT / "platform/linux"), obj, archive, "-o", run])
                check_call([*emulator, run])


if __name__ == "__main__":
    main()
