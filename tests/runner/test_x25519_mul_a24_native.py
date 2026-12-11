#!/usr/bin/env python3
"""Check the linked X25519 A24 leaf output, 64-bit status and ABI on Linux."""
import argparse
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_x25519_add_native import HARNESS, P, ROOT, W, limbs, run_cases

FACTOR = 121665

UNARY_HARNESS = (HARNESS.replace("const uint64_t *, const uint64_t *, uint64_t *",
                                "const uint64_t *, uint64_t *")
                 .replace("a[4], b[4], expected[4]; unsigned offset", "a[4], expected[4]")
                 .replace("        memcpy(in + test->offset, test->b, sizeof(test->b));\n", "")
                 .replace("(uintptr_t)in, (uintptr_t)(in + test->offset), (uintptr_t)(out + 1)",
                          "(uintptr_t)in, (uintptr_t)(out + 1)"))


def vectors():
    rng = random.Random(0x25519A24)
    cases = [0, 1, 37, 38, 39, P-1, P, P+1, 2**255, W-39, W-38, W-1]
    for k in (1, 2, FACTOR // 2, FACTOR - 2, FACTOR - 1):
        center = k * W // FACTOR
        cases.extend(range(center - 2, center + 3))
    cases.extend(rng.randrange(W) for _ in range(512))
    for a in cases:
        result = a * FACTOR
        for _ in range(2):
            result = result % W + 38 * (result // W)
        assert 0 <= result < W and result % P == a * FACTOR % P
        yield f"{{{{{limbs(a)}}}, {{{limbs(result)}}}}}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    run_cases(args.build, "crypto_x25519_mul_a24", "A24 multiplication", vectors(), UNARY_HARNESS)


if __name__ == "__main__":
    main()
