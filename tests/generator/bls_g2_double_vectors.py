"""Integer Montgomery vectors for EthLib's Jacobian doubling formula."""
from bls_g2_affine_vectors import P, mul, ordinary, vectors as affine_vectors
import random


def add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def scale(k, a):
    return (k * a[0] % P, k * a[1] % P)


def montgomery_mul(a, b):
    return mul(ordinary(a), b)


def double(point):
    x, y, z = point[:2], point[2:4], point[4:]
    if z == (0, 0):
        return point
    a = montgomery_mul(x, x)
    b = montgomery_mul(y, y)
    c = montgomery_mul(b, b)
    xb = add(x, b)
    d = scale(2, sub(sub(montgomery_mul(xb, xb), a), c))
    e = scale(3, a)
    x3 = sub(montgomery_mul(e, e), scale(2, d))
    y3 = sub(montgomery_mul(e, sub(d, x3)), scale(8, c))
    return x3 + y3 + scale(2, montgomery_mul(y, z))


def vectors():
    for point, _ in affine_vectors():
        yield point, double(point)

    edge = (P - 1, 0, 0, 0, 0, P - 2)
    yield edge, double(edge)
    rng = random.Random(0xB152381D)
    for _ in range(16):
        point = tuple(rng.randrange(P) for _ in range(6))
        yield point, double(point)
