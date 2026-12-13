"""BLS12-381 Fp2 products computed in the integer field and Montgomery encoded."""
from random import Random

from bls_fp6_mul_v import P


def vectors():
    radix = pow(2, 384, P)
    boundary = (0, 1, 2, P // 2, P - 2, P - 1)
    rng = Random(38103)
    pairs = [(x, y) for x in boundary for y in boundary]
    operands = [(a, b) for a in pairs for b in pairs]
    operands.extend(
        ((rng.randrange(P), rng.randrange(P)), (rng.randrange(P), rng.randrange(P)))
        for _ in range(64)
    )
    for (a0, a1), (b0, b1) in operands:
        yield (
            (a0 * radix % P, a1 * radix % P),
            (b0 * radix % P, b1 * radix % P),
            ((a0 * b0 - a1 * b1) * radix % P, (a0 * b1 + a1 * b0) * radix % P),
        )
