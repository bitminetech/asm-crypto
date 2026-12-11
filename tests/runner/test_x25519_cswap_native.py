#!/usr/bin/env python3
"""Check both mask values, exact state, full status, and ABI of the linked Linux leaf."""
import argparse
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_x25519_add_native import P, ROOT, W, limbs, run_cases

HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t X25519_LEAF(uint64_t *, uint64_t *, uint64_t);
struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
};
extern void abi_call(struct abi_ctx *);

struct test { uint64_t a[4], b[4], mask; };
static const struct test tests[] = { ROWS };

int main(void) {
    uint64_t peak = 0;
    const uint64_t guard = UINT64_C(0xcafebabedeadbeef);
    for (size_t i = 0; i < sizeof(tests) / sizeof(tests[0]); ++i) {
        const struct test *test = tests + i;
        uint64_t state[11] = {guard, 0, 0, 0, 0, guard, 0, 0, 0, 0, guard};
        uint64_t *a = state + 1, *b = state + 6;
        if (i % 2) {
            a = state + 6;
            b = state + 1;
        }
        memcpy(a, test->a, sizeof(test->a));
        memcpy(b, test->b, sizeof(test->b));
        struct abi_ctx ctx = {
            .fn = (uintptr_t)X25519_LEAF,
            .arg = {(uintptr_t)a, (uintptr_t)b, test->mask},
            .paint = 4096,
        };
        abi_call(&ctx);
        if (ctx.status || ctx.fault || ctx.stack != STACK_BYTES ||
            memcmp(a, test->mask ? test->b : test->a, sizeof(test->a)) ||
            memcmp(b, test->mask ? test->a : test->b, sizeof(test->b)) ||
            state[0] != guard || state[5] != guard || state[10] != guard) {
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


def vectors():
    rng = random.Random(0x25519C5)
    boundary = [0, 1, 19, 38, P-1, P, P+1, 2**255, W-P, W-1]
    pairs = [(a, b) for a in boundary for b in boundary]
    pairs.extend((rng.randrange(W), rng.randrange(W)) for _ in range(512))
    for i, (a, b) in enumerate(pairs):
        masks = ("UINT64_C(0)", "UINT64_MAX")
        for mask in masks[::1 if i % 2 == 0 else -1]:
            yield f"{{{{{limbs(a)}}}, {{{limbs(b)}}}, {mask}}}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    run_cases(args.build, "crypto_x25519_cswap", "conditional swap", vectors(), HARNESS)


if __name__ == "__main__":
    main()
