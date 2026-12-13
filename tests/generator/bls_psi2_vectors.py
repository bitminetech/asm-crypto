"""BLS G2 psi2 vectors from RFC 9380 G.3 and integer Jacobian arithmetic."""
from bls_g2_affine_vectors import P, vectors as affine_vectors

SCALAR = pow(pow(2, (P - 1) // 3, P), -1, P)
ONE = pow(2, 384, P)


def vectors():
    for point, (x0, x1, y0, y1) in affine_vectors():
        if point[4:] == (0, 0):
            yield point, point
        else:
            yield point, (SCALAR * x0 % P, SCALAR * x1 % P, -y0 % P, -y1 % P, ONE, 0)
