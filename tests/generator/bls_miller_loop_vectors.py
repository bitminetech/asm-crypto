"""Evaluate independent per-pair Miller loops over Fp2[w]/(w^6 - 1 - i)."""
from random import Random

from bls_g2_double_vectors import add, double, montgomery_mul
from bls_miller_vectors import P, R, double_step, add_step, sum_points

ONE = ((R, 0),) + ((0, 0),) * 5
X = 0xD201000000010000


def product(left, right):
    result = [(0, 0)] * 6
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            if b == (0, 0):
                continue
            c, d = montgomery_mul(a, b)
            if i + j >= 6:
                c, d = c - d, c + d
            k = (i + j) % 6
            result[k] = add(result[k], (c, d))
    return tuple(result)


def times_line(f, line):
    return product(f, (line[:2], (0, 0), line[2:4], line[4:], (0, 0), (0, 0)))


def loop(pair):
    q, p = pair[:4], pair[4:]
    point = q + (R, 0)
    t, f = point, ONE
    for i in reversed(range(63)):
        f = times_line(product(f, f), double_step(t, p))
        t = double(t)
        if X >> i & 1:
            f = times_line(f, add_step(t, q, p))
            t = sum_points(t, point)
    return t, f


def vectors():
    rng = Random(0xB150381)
    pairs = [(0,) * 6, (P - 1, R, P - 2, 0, R, P - 1), (R, 0, 0, R, R, R)]
    pairs.extend(tuple(rng.randrange(P) for _ in range(6)) for _ in range(6))
    results = [loop(pair) for pair in pairs]
    samples = [(i,) for i in range(len(pairs))]
    samples.extend([(1, 3), (3, 1), (2, 2), (3, 0), (3, 4, 5), (6, 7, 8, 5), (1, 2, 3, 4, 5, 6, 7)])
    for indices in samples:
        acc, before, after = ONE, (), ()
        for i in indices:
            point, f = results[i]
            acc = product(acc, f)
            before += pairs[i] + tuple(rng.randrange(1 << 384) for _ in range(6))
            after += pairs[i] + point
        yield len(indices), before, after, sum(acc[::2] + acc[1::2], ())
