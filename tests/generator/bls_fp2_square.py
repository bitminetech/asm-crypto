"""Independent integer BLS12-381 Fp2 squaring vectors in Montgomery form."""
from random import Random

from bls_fp6_mul_v import P


def vectors():
    radix = pow(2, 384, P)
    boundaries = (0, 1, 2, P // 2, P - 2, P - 1)
    rng = Random(38102)
    pairs = [(x, y) for x in boundaries for y in boundaries]
    pairs.extend((rng.randrange(P), rng.randrange(P)) for _ in range(64))
    for x, y in pairs:
        yield (x * radix % P, y * radix % P), (
            (x * x - y * y) * radix % P,
            (2 * x * y) * radix % P,
        )
