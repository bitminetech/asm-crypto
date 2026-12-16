"""Independent integer vectors for both signs of the BLS parameter."""
from bls_g2_double_vectors import vectors as doubles, scale
from bls_g2_mul_vectors import multiply


def vectors():
    for point, _ in doubles():
        positive = multiply(point, 0xd201000000010000)
        negative = positive[:2] + scale(-1, positive[2:4]) + positive[4:]
        yield point, positive, negative
