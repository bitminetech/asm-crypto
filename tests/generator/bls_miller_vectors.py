"""Independent Montgomery evaluation of both BLS12-381 Miller lines and state transitions."""

from bls_g2_affine_vectors import P, R
from bls_g2_add_vectors import sum_points
from bls_g2_double_vectors import montgomery_mul as mul, vectors as doubles, sub, scale


def double_step(t, p):
    x, y, z = t[:2], t[2:4], t[4:]
    xp, yp = (p[0], 0), (p[1], 0)
    xx, zz = mul(x, x), mul(z, z)
    c0 = sub(scale(3, mul(xx, x)), scale(2, mul(y, y)))
    c2 = scale(-3, mul(mul(xx, zz), xp))
    c3 = scale(2, mul(mul(y, mul(z, zz)), yp))
    return c0 + c2 + c3


def add_step(t, q, p):
    x, y, z = t[:2], t[2:4], t[4:]
    xq, yq = q[:2], q[2:]
    xp, yp = (p[0], 0), (p[1], 0)
    zz = mul(z, z)
    n = sub(mul(yq, mul(zz, z)), y)
    d = mul(sub(mul(xq, zz), x), z)
    return sub(mul(n, xq), mul(d, yq)) + scale(-1, mul(n, xp)) + mul(d, yp)


def vectors(addition):
    points = list(doubles())
    for i, (t, twice) in enumerate(points):
        for p in [(0, 0), (R, P - 1), (points[i - 1][0][0], t[2])]:
            if not addition:
                yield t, (0,) * 4, p, twice, double_step(t, p)
                continue
            for q in [points[i - 1][0][:4], t[:4], t[:2] + scale(-1, t[2:4])]:
                yield t, q, p, sum_points(t, q + (R, 0)), add_step(t, q, p)
