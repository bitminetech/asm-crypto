"""Cofactor clearing via the RFC 9380 G.3 sequence and integer Montgomery arithmetic."""
from bls_g2_affine_vectors import P, R, affine, mul
from bls_g2_double_vectors import double, scale, vectors as doubles
from bls_g2_add_vectors import sum_points
from bls_g2_mul_vectors import multiply
from bls_psi_vectors import C1, C2
from bls_psi2_vectors import SCALAR


def neg(p):
    return p[:2] + scale(-1, p[2:4]) + p[4:]


def signed(p):
    return neg(multiply(p, 0xd201000000010000))


def psi(p, twice=False):
    if p[4:] == (0, 0):
        return p
    x, u, y, v = affine(p[:2], p[2:4], p[4:])
    if twice:
        return SCALAR * x % P, SCALAR * u % P, -y % P, -v % P, R, 0
    return mul(C1, (x, -u)) + mul(C2, (y, -v)) + (R, 0)


def clear(p):
    t1 = signed(p)
    t2 = psi(p)
    t3 = sum_points(psi(double(p), twice=True), neg(t2))
    t2 = signed(sum_points(t1, t2))
    return sum_points(sum_points(sum_points(t3, t2), neg(t1)), neg(p))


def vectors():
    for point, _ in doubles():
        yield point, clear(point)
