#!/usr/bin/env python3
"""Check the production roots leaf with the Linux ABI harness and EthLib's root formula."""
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory

from test_bls_fp_canonical_standard_native import globalize_elf_symbol

ROOT = Path(__file__).resolve().parents[2]
MODULUS = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
LEAF = "crypto_kzg_roots_of_unity"


def cases():
    radix = 2**256 % MODULUS
    tables = []
    for log_order in range(1, 14):
        order = 2**log_order
        root = pow(7, (MODULUS - 1) // order, MODULUS)
        montgomery = radix
        table = []
        for _ in range(order):
            table += [f"0x{(montgomery >> (64 * limb)) % 2**64:016x}ULL" for limb in range(4)]
            montgomery = montgomery * root % MODULUS
        tables.append((order, len(table), ",\n".join(
            ", ".join(table[start:start + 4]) for start in range(0, len(table), 4))))
    return tables


def source(stack_bound, vectors):
    rows = ",\n".join(f"{{{order}, expected_{order}}}" for order, _, _ in vectors)
    tables = "\n".join(f"static const uint64_t expected_{order}[{words}] = {{\n{payload}\n}};"
                       for order, words, payload in vectors)
    return r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern uint64_t crypto_kzg_roots_of_unity(const uint64_t *, uint64_t *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

TABLES
static const struct { uint64_t order; const uint64_t *expected; } rows[] = {ROWS};

int main(void) {
    size_t passed = 0;
    for (size_t i = 0; i < sizeof(rows) / sizeof(rows[0]); ++i) {
        uint64_t order = rows[i].order;
        size_t bytes = 32 * order;
        uint64_t *buffer = malloc(bytes + 16);
        if (!buffer) return 2;
        for (unsigned fill = 0; fill < 2; ++fill) {
            uint64_t input[3] = {0x8888888888888888ULL, order, 0x9999999999999999ULL};
            uint64_t snapshot[3];
            memcpy(snapshot, input, sizeof(input));
            memset(buffer + 1, fill ? 0xff : 0xa5, bytes);
            buffer[0] = 0x1122334455667788ULL;
            buffer[1 + 4 * order] = 0x8877665544332211ULL;
            abi_ctx call = {0};
            call.fn = (uintptr_t)crypto_kzg_roots_of_unity;
            call.arg[0] = (uintptr_t)(input + 1);
            call.arg[1] = (uintptr_t)(buffer + 1);
            call.paint = 8192;
            abi_call(&call);
            if (call.status || call.fault || !call.stack || call.stack > STACK_BOUND ||
                memcmp(input, snapshot, sizeof(input)) ||
                buffer[0] != 0x1122334455667788ULL ||
                buffer[1 + 4 * order] != 0x8877665544332211ULL ||
                memcmp(buffer + 1, rows[i].expected, bytes)) {
                fprintf(stderr, "order=%llu fill=%u status=%llu ABI=%llx stack=%llu\n",
                    (unsigned long long)order, fill, (unsigned long long)call.status,
                    (unsigned long long)call.fault, (unsigned long long)call.stack);
                return 1;
            }
            ++passed;
        }
        free(buffer);
    }
    printf("PASS %zu complete roots tables, ABI and stack bound\n", passed);
    return 0;
}
""".replace("ROWS", rows).replace("TABLES", tables).replace("STACK_BOUND", str(stack_bound))


def main():
    targets = (
        ("x86_64", "x86_64-linux-gnu", ("-march=x86-64",), (), 336),
        ("arm64", "aarch64-linux-gnu", ("-march=armv8-a",), ("qemu-aarch64",), 368),
        ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d"), ("qemu-riscv64",), 480),
    )
    vectors = cases()
    with TemporaryDirectory() as scratch:
        path = Path(scratch)
        obj = path / "member.o"
        run = path / "direct"
        c = path / "direct.c"
        for isa, target, flags, emulator, stack in targets:
            c.write_text(source(stack, vectors))
            for variant in ("", "-sha") if isa != "riscv64" else ("",):
                print(f"linux-{isa}{variant}", flush=True)
                archive = ROOT / "build" / f"linux-{isa}" / f"libasm-crypto{variant}.a"
                member = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
                obj.write_bytes(check_output(["llvm-ar", "p", archive, member]))
                globalize_elf_symbol(obj, LEAF)
                check_call(["clang", f"--target={target}", *flags, "-O2", "-Werror", "-static",
                            "-fuse-ld=lld", c, ROOT / "tests/runner" / f"abi_{isa}.s",
                            "-I" + str(ROOT / "platform/linux"), obj, archive, "-o", run])
                check_call([*emulator, str(run)])


if __name__ == "__main__":
    main()
