"""BLS G2 psi vectors from RFC 9380 G.3 and integer Jacobian arithmetic."""
from bls_g2_affine_vectors import P, R, inverse, mul, vectors as affine_vectors


def power(value, exponent):
    result = (1, 0)
    while exponent:
        if exponent & 1:
            result = mul(result, value)
        value = mul(value, value)
        exponent >>= 1
    return result


C1 = inverse(power((1, 1), (P - 1) // 3))
C2 = inverse(power((1, 1), (P - 1) // 2))


def vectors():
    for point, (x0, x1, y0, y1) in affine_vectors():
        if point[4:] == (0, 0):
            yield point, point
        else:
            yield point, mul(C1, (x0, -x1)) + mul(C2, (y0, -y1)) + (R, 0)
