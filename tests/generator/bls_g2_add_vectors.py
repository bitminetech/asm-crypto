"""Independent integer Montgomery vectors for Jacobian addition over Fp2."""
from bls_g2_affine_vectors import P, R
from bls_g2_double_vectors import add, sub, scale, montgomery_mul as mul, double, vectors as doubles


def sum_points(p, q):
    x, y, z = p[:2], p[2:4], p[4:]
    u, v, w = q[:2], q[2:4], q[4:]
    if z == (0, 0):
        return q
    if w == (0, 0):
        return p
    z2, w2 = mul(z, z), mul(w, w)
    a, b = mul(x, w2), mul(u, z2)
    c, d = mul(y, mul(w, w2)), mul(v, mul(z, z2))
    if a == b:
        return double(p) if c == d else (R, 0, R, 0, 0, 0)
    h, r = sub(b, a), scale(2, sub(d, c))
    i = scale(4, mul(h, h))
    j, t = mul(h, i), mul(a, i)
    ox = sub(sub(mul(r, r), j), scale(2, t))
    oy = sub(mul(r, sub(t, ox)), scale(2, mul(c, j)))
    return ox + oy + scale(2, mul(mul(z, w), h))


def vectors():
    infinity = (P - 1, 2, 13, 40, 0, 0)
    factor = (9 * R % P, 5 * R % P)
    square = mul(factor, factor)
    points = [point for point, _ in doubles()]
    for index, p in enumerate(points):
        inverse = p[:2] + scale(-1, p[2:4]) + p[4:]
        scaled = mul(p[:2], square) + mul(p[2:4], mul(square, factor)) + mul(p[4:], factor)
        for q in (points[index - 1], double(p), p, inverse, scaled, infinity):
            yield p, q, sum_points(p, q)
        yield infinity, p, sum_points(infinity, p)
