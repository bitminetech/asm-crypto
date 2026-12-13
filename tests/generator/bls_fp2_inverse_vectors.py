"""Integer BLS12-381 Fp2 inverse vectors in canonical Montgomery form."""
from random import Random

P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)


def vectors():
    radix = pow(2, 384, P)
    boundaries = (0, 1, 2, P // 2, P - 2, P - 1)
    rng = Random(38103)
    inputs = [(x, y) for x in boundaries for y in boundaries]
    inputs.extend((rng.randrange(P), rng.randrange(P)) for _ in range(64))
    for x, y in inputs:
        inv_norm = pow((x * x + y * y) % P, P - 2, P)
        yield (x * radix % P, y * radix % P), (
            x * inv_norm * radix % P,
            -y * inv_norm * radix % P,
        )
