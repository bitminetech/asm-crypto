#!/usr/bin/env python3
"""Check linked X25519 field multiplication, full status, ABI and stack."""

import argparse
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_x25519_add_native import HARNESS, P, ROOT, W, limbs, run_cases

MUL_HARNESS = HARNESS.replace(
    '#include <string.h>',
    '#include <string.h>\n#ifdef __x86_64__\n#define MUL_FRAME 80\n#else\n#define MUL_FRAME 64\n#endif',
).replace('STACK_BYTES', 'MUL_FRAME')


def vectors():
    rng = random.Random(0x25519F13D)
    corners = [0, 1, 37, 38, 39, P - 1, P, P + 1, 2**255, W - 39, W - 38, W - 1]
    cases = [(a, b, 4) for a in corners for b in corners]
    cases += [(rng.randrange(W), rng.randrange(W), 4) for _ in range(512)]
    cases += [(a, a, 0) for a in corners]
    for offset in (1, 2, 3):
        for _ in range(16):
            data = rng.getrandbits(64 * (4 + offset))
            cases.append((data % W, (data >> (64 * offset)) % W, offset))
    for a, b, offset in cases:
        representative = a * b
        for _ in range(3):
            carry, representative = divmod(representative, W)
            representative += 38 * carry
        assert 0 <= representative < W and representative % P == a * b % P
        yield f"{{{{{limbs(a)}}}, {{{limbs(b)}}}, {{{limbs(representative)}}}, {offset}}}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    run_cases(args.build, "crypto_x25519_mul", "field multiplication", vectors(), MUL_HARNESS)


if __name__ == "__main__":
    main()
