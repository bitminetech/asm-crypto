"""Integer Fp2 vectors for canonical little-endian Montgomery Jacobian coordinates."""
from random import Random

P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)
R = pow(2, 384, P)
R_INVERSE = pow(R, -1, P)
ZERO = (0, 0)


def mul(left, right):
    a, b = left
    c, d = right
    return ((a * c - b * d) % P, (a * d + b * c) % P)


def montgomery(value):
    return tuple(n * R % P for n in value)


def ordinary(value):
    return tuple(n * R_INVERSE % P for n in value)


def inverse(value):
    a, b = value
    norm_inverse = pow((a * a + b * b) % P, -1, P)
    return (a * norm_inverse % P, -b * norm_inverse % P)


def affine(x, y, z):
    if z == ZERO:
        return ZERO + ZERO
    zi = inverse(ordinary(z))
    zi2 = mul(zi, zi)
    return mul(x, zi2) + mul(y, mul(zi2, zi))


def vectors():
    # EthLib G2.generator at 784bccaf1632af158cbe8fd7c056137cfd6c47b8.
    gx = montgomery((
        0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
        0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e,
    ))
    gy = montgomery((
        0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
        0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be,
    ))
    for z in ((1, 0), (0, 1), (2, 1), (P - 1, P - 1)):
        z2 = mul(z, z)
        yield mul(gx, z2) + mul(gy, mul(z2, z)) + montgomery(z), gx + gy
    top = (P - 1, P - 1)
    points = [(ZERO, ZERO, ZERO), (gx, gy, ZERO), (top, top, (1, 0)),
              (top, top, (0, 1)), (top, top, top), (ZERO, top, top), (top, ZERO, top)]
    rng = Random(0xB152AFF1)
    points.extend(tuple((rng.randrange(P), rng.randrange(P)) for _ in range(3))
                  for _ in range(64))
    for x, y, z in points:
        yield x + y + z, affine(x, y, z)
