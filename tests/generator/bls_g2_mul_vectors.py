"""Independent integer Montgomery vectors for the 256-bit G2 scalar interface."""
from bls_g2_add_vectors import R, double, sum_points, doubles


def multiply(point, scalar):
    infinity = (R, 0, R, 0, 0, 0)
    result = infinity
    for bit in reversed(range(256)):
        result = double(result)
        result = sum_points(result, point if scalar >> bit & 1 else infinity)
    return sum_points(result, infinity)


def vectors():
    order = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
    points = [p for p, _ in doubles()]
    for index in (0, 2, 5, 8, 11):
        point = points[index]
        for scalar in (0, 1, 2, 3, 1 << 63, 1 << 64, (1 << 128) | 1, 1 << 192,
                       order - 1, order, order + 1, 1 << 255, (1 << 256) - 1,
                       int("a5" * 32, 16)):
            yield point, scalar, multiply(point, scalar)
