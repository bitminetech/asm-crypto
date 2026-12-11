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
LEAF = "crypto_kzg_fr_mul"


def limbs(value):
    return "{" + ", ".join(f"UINT64_C(0x{(value >> (64 * i)) & (2**64 - 1):016x})"
                            for i in range(4)) + "}"


def source(stack):
    rng = random.Random(0x4652535542)
    values = [0, 1, MODULUS - 1, MODULUS - 2, MODULUS, MODULUS + 1, (1 << 256) % MODULUS, (1 << 256) - 1]
    values.extend(a for n in (1, 63, 64, 127, 128, 191, 192, 254, 255)
                  for a in ((1 << n) - 1, 1 << n, (1 << n) + 1))
    cases = [(a, b) for a in values for b in (0, 1, MODULUS - 2, MODULUS - 1)]
    cases.extend((a, a) for a in values if a < MODULUS)
    inverse = pow(1 << 256, -1, MODULUS)
    cases.extend((rng.getrandbits(256), rng.randrange(MODULUS)) for _ in range(512))
    # One-word partial overlaps with both directions of aliasing.
    for _ in range(32):
        words = [rng.randrange(1 << 62) for _ in range(5)]
        a = sum(x << (64 * i) for i, x in enumerate(words[:4]))
        b = sum(x << (64 * i) for i, x in enumerate(words[1:]))
        cases.extend(((a, b, 1), (b, a, 2)))
    rows = []
    for a, b, *overlap in cases:
        layout = overlap[0] if overlap else 3 if a == b else 0
        rows.append(f"  {{{limbs(a)}, {limbs(b)}, {limbs(a * b * inverse % MODULUS)}, {layout}}}")
    rows = ",\n".join(rows)
    return r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_kzg_fr_mul(const uint64_t *, const uint64_t *, uint64_t *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
struct vector { uint64_t left[4], right[4], expected[4]; unsigned layout; };
static const struct vector vectors[] = {
ROWS
};
int main(void) {
    const uint64_t guard = UINT64_C(0x123456789abcdef0);
    size_t passed = 0;
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        for (unsigned fill = 0; fill < 2; ++fill) {
            uint64_t inputs[8], output[6];
            const struct vector *v = &vectors[i];
            uint64_t *left = inputs + (v->layout == 2 ? 1 : 0);
            uint64_t *right = inputs + (v->layout == 0 ? 4 : v->layout == 1 ? 1 : 0);
            memcpy(left, v->left, sizeof(v->left));
            memcpy(right, v->right, sizeof(v->right));
            memset(output, fill ? 0xff : 0xa5, sizeof(output));
            output[0] = output[5] = guard;
            abi_ctx call = {0};
            call.fn = (uintptr_t)crypto_kzg_fr_mul;
            call.arg[0] = (uintptr_t)left;
            call.arg[1] = (uintptr_t)right;
            call.arg[2] = (uintptr_t)(output + 1);
            call.paint = 8192;
            abi_call(&call);
            if (call.status || call.fault || call.stack != STACK ||
                memcmp(left, v->left, sizeof(v->left)) ||
                memcmp(right, v->right, sizeof(v->right)) ||
                memcmp(output + 1, v->expected, sizeof(v->expected)) ||
                output[0] != guard || output[5] != guard) {
                fprintf(stderr, "case %zu paint %u, status=%llu fault=%llx stack=%llu\n", i, fill,
                        (unsigned long long)call.status, (unsigned long long)call.fault,
                        (unsigned long long)call.stack);
                return 1;
            }
            ++passed;
        }
    }
    printf("PASS %zu direct Fr multiplication cases, ABI and stack bound\n", passed);
    return 0;
}
'''.replace("ROWS", rows).replace("STACK", str(stack))


def main():
    targets = (
        ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 48),
        ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 0),
        ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 80),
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
