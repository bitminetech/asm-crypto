#!/usr/bin/env python3
"""Exercise the linked private ABI on each Linux baseline and accelerated build."""
from pathlib import Path
import random
from subprocess import check_call, check_output
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_fp_canonical_standard_native import globalize_elf_symbol

ROOT = Path(__file__).resolve().parents[2]
MODULUS = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
LEAF = "crypto_kzg_fr_to_bytes"


def limbs(value):
    return "{" + ", ".join(f"UINT64_C(0x{(value >> (64 * i)) & (2**64 - 1):016x})"
                            for i in range(4)) + "}"


def bytes_be(value):
    return "{" + ", ".join(f"0x{byte:02x}" for byte in value.to_bytes(32, "big")) + "}"


def source(stack):
    rng = random.Random(0x465243414e)
    values = [0, 1, MODULUS - 2, (1 << 256) - 1]
    values.extend(k * MODULUS + d for k in (1, 2) for d in (-1, 0, 1))
    values.append((1 << 256) % MODULUS)
    values.extend(a for n in (1, 63, 64, 127, 128, 191, 192, 254, 255)
                  for a in ((1 << n) - 1, 1 << n, (1 << n) + 1))
    values.extend(rng.getrandbits(256) for _ in range(512))
    rows = ",\n".join("  {" + limbs(a) + ", " + bytes_be(a * pow(2**256, -1, MODULUS) % MODULUS) + "}" for a in values)
    return r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_kzg_fr_to_bytes(const uint64_t *, uint8_t *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
struct vector { uint64_t input[4]; uint8_t expected[32]; };
static const struct vector vectors[] = {
ROWS
};
int main(void) {
    size_t passed = 0;
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        for (unsigned fill = 0; fill < 2; ++fill) {
            uint64_t input[4];
            _Alignas(8) uint8_t output[48], expected[48];
            const size_t offset = 8 + fill;
            memcpy(input, vectors[i].input, sizeof(input));
            memset(output, fill ? 0xff : 0xa5, sizeof(output));
            memcpy(expected, output, sizeof(expected));
            memcpy(expected + offset, vectors[i].expected, sizeof(input));
            abi_ctx call = {0};
            call.fn = (uintptr_t)crypto_kzg_fr_to_bytes;
            call.arg[0] = (uintptr_t)input;
            call.arg[1] = (uintptr_t)(output + offset);
            call.paint = 8192;
            abi_call(&call);
            if (call.status || call.fault || call.stack != STACK ||
                memcmp(input, vectors[i].input, sizeof(input)) ||
                memcmp(output, expected, sizeof(output))) {
                fprintf(stderr, "case %zu paint %u, status=%llu fault=%llx stack=%llu\n", i, fill,
                        (unsigned long long)call.status, (unsigned long long)call.fault,
                        (unsigned long long)call.stack);
                return 1;
            }
            ++passed;
        }
    }
    printf("PASS %zu direct Fr serialization cases, ABI and stack bound\n", passed);
    return 0;
}
'''.replace("ROWS", rows).replace("STACK", str(stack))


def main():
    targets = (
        ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 240),
        ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 256),
        ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 368),
    )
    with TemporaryDirectory() as scratch:
        path = Path(scratch)
        obj = path / "member.o"
        run = path / "direct"
        c = path / "direct.c"
        for isa, target, flags, emulator, stack in targets:
            c.write_text(source(stack))
            for variant in ("", "-sha") if isa != "riscv64" else ("",):
                print(f"linux-{isa}{variant}", flush=True)
                archive = ROOT / "build" / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                member = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
                obj.write_bytes(check_output(["llvm-ar", "p", archive, member]))
                globalize_elf_symbol(obj, LEAF)
                check_call(["clang", f"--target={target}", *flags, "-O2", "-Werror", "-static",
                            "-fuse-ld=lld", c, ROOT / "tests/runner" / f"abi_{isa}.s",
                            "-I" + str(ROOT / "platform/linux"), obj, archive, "-o", run])
                check_call([*emulator, run])


if __name__ == "__main__":
    main()
