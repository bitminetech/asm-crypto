#!/usr/bin/env python3
"""Check the linked X25519 subtraction leaf, input overlap and ABI on Linux."""

import argparse
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_x25519_add_native import ROOT, P, W, limbs, run_cases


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
        n = a - b
        for _ in range(2):
            if n < 0:
                n += W - 38
        assert 0 <= n < W and n % P == (a - b) % P
        yield f"{{{{{limbs(a)}}}, {{{limbs(b)}}}, {{{limbs(n)}}}, {offset}}}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    run_cases(args.build, "crypto_x25519_sub", "subtraction", vectors())


if __name__ == "__main__":
    main()
