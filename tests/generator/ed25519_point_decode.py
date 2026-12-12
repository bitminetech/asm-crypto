"""Generate decoder vectors using inversion and independent square-root recovery."""

import random

P = 2**255 - 19
D = -121665 * pow(121666, -1, P) % P
SQRT_MINUS_ONE = pow(2, (P - 1) // 4, P)

# RFC 8032 §7.1 test public keys.
RFC_KEYS = (
    "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
    "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
    "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
)


def expected(encoded):
    y = encoded % 2**255
    sign = encoded >> 255
    if y >= P:
        return (0, 0, 0, 0), 5
    a = (y*y - 1) * pow((D*y*y + 1) % P, -1, P) % P
    x = pow(a, (P + 3) // 8, P)
    if x*x % P != a:
        x = x * SQRT_MINUS_ONE % P
    if x*x % P != a or (x == 0 and sign):
        return (0, 0, 0, 0), 5
    if x % 2 != sign:
        x = P - x
    return (x, y, 1, x*y % P), 0


def cases():
    rng = random.Random(803225519)
    ordinates = [*range(24), *range(P - 4, 2**255),
                 *[1 << bit for bit in (63, 64, 127, 128, 191, 192, 253, 254)],
                 *[rng.randrange(2**255) for _ in range(64)],
                 *[int.from_bytes(bytes.fromhex(key), "little") % 2**255 for key in RFC_KEYS]]
    for y in sorted(set(ordinates)):
        for sign in (0, 1):
            encoding = y | sign << 255
            point, status = expected(encoding)
            yield encoding, point, status
