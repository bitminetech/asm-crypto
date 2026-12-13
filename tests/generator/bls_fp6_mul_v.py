"""Fp6 multiplication by v according to the pinned EthLib component formula."""
from random import Random

from bls_fp6_sub import P


def cases():
    yield (0,) * 6
    for lane in range(6):
        for value in (1, P - 1):
            yield tuple(value if i == lane else 0 for i in range(6))
    for bits in (32, 64, 128, 192, 256, 320, 380):
        top = (1 << bits) - 1
        yield (top, 2, top - 1, 3, top, 1)
        yield (3, top - 1, 2, top, 1, top)
    yield (1, 2, 3, 4, P - 1, P - 1)
    rng = Random(381)
    for _ in range(64):
        yield tuple(rng.randrange(P) for _ in range(6))


def vectors():
    for a in cases():
        x, y = a[-2:]
        yield a, ((x - y) % P, (x + y) % P, *a[:4])
