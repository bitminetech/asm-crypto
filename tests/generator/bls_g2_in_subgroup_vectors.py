"""Integer Montgomery checks for the G2 subgroup test and its raw coordinate contract."""
from bls_g2_affine_vectors import P, R, montgomery, mul
from bls_g2_double_vectors import vectors as doubles
from bls_g2_add_vectors import sum_points
from bls_g2_mul_vectors import multiply
from bls_clear_cofactor_vectors import psi

ORDER = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001


def vectors():
    for i, (point, _) in enumerate(doubles()):
        residual = sum_points(psi(point), multiply(point, 0xd201000000010000))
        expected = residual[4:] == (0, 0)
        if i < 6 and expected != (multiply(point, ORDER)[4:] == (0, 0)):
            raise ValueError("subgroup predicate differs for the generator or infinity")
        yield point, int(expected)

    # For x = i the twist equation gives y² = 4 + 3i. Pick a² = -1/2 and b = 3/(2a).
    a = pow((P - 1) // 2, (P + 1) // 4, P)
    y = (a, 3 * pow(2 * a, -1, P) % P)
    outside = (0, R) + montgomery(y) + (R, 0)
    if mul(y, y) != (4, 3) or multiply(outside, ORDER)[4:] == (0, 0):
        raise ValueError("expected an on-curve point outside the prime-order subgroup")
    yield outside, 0
