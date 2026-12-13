"""BLS compressed G2 encodings from integer Jacobian arithmetic."""
from bls_g2_affine_vectors import P, affine, montgomery
from bls_g2_affine_vectors import vectors as affine_vectors


def compress(point, xy):
    if point[4:] == (0, 0):
        return b"\xc0" + bytes(95)
    # xy is still Montgomery. Serialize the ordinary c1, then c0.
    radix_inverse = pow(2**384, -1, P)
    x0, x1, y0, y1 = (n * radix_inverse % P for n in xy)
    sign = y1 if y1 else y0
    result = bytearray(x1.to_bytes(48, "big") + x0.to_bytes(48, "big"))
    result[0] |= 0xA0 if sign > P - sign else 0x80
    return bytes(result)


def vectors():
    for point, xy in affine_vectors():
        yield point, compress(point, xy)
    x = montgomery((P - 1, 1))
    z = montgomery((1, 0))
    half = P // 2
    for y0, y1 in ((0, 0), (half, 0), (half + 1, 0), (half + 1, half),
                   (half, half + 1), (P - 1, 1)):
        y = montgomery((y0, y1))
        point = x + y + z
        yield point, compress(point, affine(x, y, z))
