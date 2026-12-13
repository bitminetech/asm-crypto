"""Independent integer vectors for canonical Montgomery Jacobian coordinates."""
from random import Random

P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)


def vectors():
    radix = pow(2, 384, P)
    radix_inverse = pow(radix, -1, P)
    rng = Random(0xB15A771)
    points = [(0, 0, 0), (P - 1, P - 1, 0), (P - 1, P - 1, radix),
              (P - 1, P - 1, 1), (P - 1, P - 1, P - 1),
              (0, P - 1, P - 1), (P - 1, 0, P - 1)]
    points.extend(tuple(rng.randrange(P) for _ in range(3)) for _ in range(64))
    for x, y, z in points:
        if z == 0:
            yield (x, y, z), (0, 0)
        else:
            inverse = pow(z * radix_inverse % P, -1, P)
            yield (x, y, z), (x * inverse**2 % P, y * inverse**3 % P)
