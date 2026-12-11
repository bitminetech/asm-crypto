#!/usr/bin/env python3
"""Check the linked X25519 addition leaf, input overlap and ABI on Linux."""
import argparse
from pathlib import Path
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_ed25519_fe_freeze_standard_native import globalize_elf_symbol

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_x25519_add"
P = 2**255 - 19
W = 2**256
TARGETS = {
    "x86_64": ("x86_64-linux-gnu", ["-march=x86-64"], [], 8),
    "arm64": ("aarch64-linux-gnu", ["-march=armv8-a"], ["qemu-aarch64"], 0),
    "riscv64": ("riscv64-linux-gnu", ["-march=rv64gc", "-mabi=lp64d"], ["qemu-riscv64"], 0),
}


def limbs(value):
    return ", ".join(f"UINT64_C(0x{(value >> (64*i)) & (2**64-1):016x})" for i in range(4))


def vectors():
    rng = random.Random(0x25519)
    boundary = [0, 1, 37, 38, 39, P-1, P, P+1, 2**255, W-39, W-38, W-1]
    cases = [(a, b, 4) for a in boundary for b in boundary]
    cases += [(rng.randrange(W), rng.randrange(W), 4) for _ in range(512)]
    cases += [(a, a, 0) for a in boundary]
    for off in (1, 2, 3):
        for _ in range(16):
            data = rng.getrandbits(64 * (4 + off))
            cases.append((data % W, (data >> (64 * off)) % W, off))
    for a, b, offset in cases:
        n = a + b
        for _ in range(2):
            n = n % W + 38 * (n // W)
        assert 0 <= n < W and n % P == (a + b) % P
        yield f"{{{{{limbs(a)}}}, {{{limbs(b)}}}, {{{limbs(n)}}}, {offset}}}"


HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t X25519_LEAF(const uint64_t *, const uint64_t *, uint64_t *);
struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
};
extern void abi_call(struct abi_ctx *);

struct test { uint64_t a[4], b[4], expected[4]; unsigned offset; };
static const struct test tests[] = { ROWS };

int main(void) {
    uint64_t peak = 0;
    const uint64_t guard = UINT64_C(0xcafebabedeadbeef);
    for (size_t i = 0; i < sizeof(tests) / sizeof(tests[0]); ++i) {
        const struct test *test = tests + i;
        uint64_t in[8] = {0}, before[8];
        uint64_t out[6] = {guard, ~i, i, ~i, i, guard};
        memcpy(in, test->a, sizeof(test->a));
        memcpy(in + test->offset, test->b, sizeof(test->b));
        memcpy(before, in, sizeof(in));

        struct abi_ctx ctx = {
            .fn = (uintptr_t)X25519_LEAF,
            .arg = {(uintptr_t)in, (uintptr_t)(in + test->offset), (uintptr_t)(out + 1)},
            .paint = 4096
        };
        abi_call(&ctx);
        if (ctx.status || ctx.fault || ctx.stack != STACK_BYTES ||
            memcmp(out + 1, test->expected, sizeof(test->expected)) ||
            memcmp(in, before, sizeof(in)) || out[0] != guard || out[5] != guard) {
            fprintf(stderr, "case %zu failed: status=%llu ABI=%llx stack=%llu\n", i,
                    (unsigned long long)ctx.status, (unsigned long long)ctx.fault,
                    (unsigned long long)ctx.stack);
            return 1;
        }
        if (ctx.stack > peak)
            peak = ctx.stack;
    }
    printf("PASS %zu direct X25519 OPERATION cases, max stack=%llu\n",
           sizeof(tests) / sizeof(tests[0]), (unsigned long long)peak);
}
"""


def run_cases(build, leaf, operation, cases, template=HARNESS):
    rows = ",\n".join(cases)
    harness = (template.replace("X25519_LEAF", leaf)
               .replace("OPERATION", operation).replace("ROWS", rows))
    for isa, (target, flags, emulator, stack) in TARGETS.items():
        profiles = ("",) if isa == "riscv64" else ("", "-sha")
        for suffix in profiles:
            directory = build / f"linux-{isa}"
            archive = (directory / f"libasm-crypto{suffix}.a").resolve()
            with tempfile.TemporaryDirectory() as tmp:
                tmp = Path(tmp)
                obj = tmp / "x25519.o"
                obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, obj.name]))
                if obj.read_bytes() != (directory / obj.name).read_bytes():
                    raise ValueError(f"{archive}: member differs from the checked object")
                globalize_elf_symbol(obj, leaf)
                source = tmp / "test.c"
                source.write_text(harness.replace("STACK_BYTES", str(stack)))
                test = tmp / "test"
                abi = ROOT / f"tests/runner/abi_{isa}.s"
                subprocess.run([
                    "clang", "--target=" + target, *flags, "-Werror", "-Wall", "-Wextra",
                    "-O2", "-static", "-fuse-ld=lld", f"-I{ROOT / 'platform/linux'}",
                    source, abi, obj, archive, "-o", test
                ], check=True)
                print(f"linux-{isa}{suffix}", flush=True)
                subprocess.run([*emulator, test], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    run_cases(args.build, LEAF, "addition", vectors())


if __name__ == "__main__":
    main()
