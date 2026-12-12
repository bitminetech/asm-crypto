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
LEAF = "crypto_kzg_fr_pow"


def limbs(value):
    return "{" + ", ".join(f"UINT64_C(0x{(value >> (64 * i)) & (2**64 - 1):016x})"
                            for i in range(4)) + "}"


def source(stack):
    rng = random.Random(0x4652504F57)
    mask = (1 << 256) - 1
    radix = (1 << 256) % MODULUS
    decode = pow(radix, -1, MODULUS)
    bases = [0, 1, radix, MODULUS - radix, MODULUS - 1]
    edges = [0, 1, 2, 3, MODULUS - 1, MODULUS, MODULUS + 1, mask]
    edges.extend(e for n in (63, 64, 65, 127, 128, 129, 191, 192, 193, 254, 255)
                 for e in ((1 << n) - 1, 1 << n, (1 << n) + 1))
    values = [(a, e, False) for a in bases for e in edges]
    values.extend((a, a, True) for a in bases)
    values.extend((rng.randrange(MODULUS), rng.getrandbits(256), False) for _ in range(128))
    rows = ",\n".join("  {" + ", ".join(
        (limbs(a), limbs(e), limbs(pow(a * decode % MODULUS, e, MODULUS) * radix % MODULUS),
         str(int(overlap)))) + "}" for a, e, overlap in values)
    return r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_kzg_fr_pow(const uint64_t *, const uint64_t *, uint64_t *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
struct vector { uint64_t base[4], exponent[4], expected[4]; int overlap; };
static const struct vector vectors[] = {
ROWS
};
int main(void) {
    size_t passed = 0;
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        for (unsigned fill = 0; fill < 2; ++fill) {
            _Alignas(8) uint8_t input[96], original[96];
            _Alignas(8) uint8_t output[48], expected[48];
            const size_t offset = 8;
            uint8_t *base = input + offset;
            uint8_t *exponent = vectors[i].overlap ? base : input + 56;
            memset(input, 0x3c, sizeof(input));
            memcpy(base, vectors[i].base, 32);
            memcpy(exponent, vectors[i].exponent, 32);
            memcpy(original, input, sizeof(input));
            memset(output, fill ? 0xff : 0xa5, sizeof(output));
            memcpy(expected, output, sizeof(expected));
            memcpy(expected + offset, vectors[i].expected, 32);
            abi_ctx call = {0};
            call.fn = (uintptr_t)crypto_kzg_fr_pow;
            call.arg[0] = (uintptr_t)base;
            call.arg[1] = (uintptr_t)exponent;
            call.arg[2] = (uintptr_t)(output + offset);
            call.paint = 8192;
            abi_call(&call);
            if (call.status != 0 || call.fault ||
                call.stack == 0 || call.stack > ACCEPT_STACK ||
                memcmp(input, original, sizeof(input)) ||
                memcmp(output, expected, sizeof(output))) {
                fprintf(stderr, "case %zu paint %u, status=%llu fault=%llx stack=%llu\n", i, fill,
                        (unsigned long long)call.status, (unsigned long long)call.fault,
                        (unsigned long long)call.stack);
                return 1;
            }
            ++passed;
        }
    }
    printf("PASS %zu direct Fr exponentiation cases, ABI and stack bound\n", passed);
    return 0;
}
'''.replace("ROWS", rows).replace("ACCEPT_STACK", str(stack))


def main():
    targets = (
        ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 208),
        ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 192),
        ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 288),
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
