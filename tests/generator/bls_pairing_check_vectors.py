"""Pairing identities over public multiples of the two EthLib generators."""
from bls_g2_affine_vectors import P, R, vectors as g2_affine

# EthLib G1.generator, 784bccaf1632af158cbe8fd7c056137cfd6c47b8.
GX = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
GY = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1


def vectors():
    # Projective rescalings, cancellation across group boundaries and
    # skipped entries both before and after a four-pair flush.
    points = [point for point, _ in list(g2_affine())[:4]]
    for actions in ("", "p", "q", "pqppq", "+", "-", "+-", "-+", "++", "++-",
                    "+pq-", "+-+-", "++++", "++++-", "++--q", "p+p++-q--",
                    "++++----", "++++q----", "+-+-+-+-+", "++++----pq+-"):
        pairs = []
        for i, op in enumerate(actions):
            z = (1, 2, 7, P - 1)[i % 4]
            y = -GY if op == "-" else GY
            p = (GX * z**2 * R % P, y * z**3 * R % P, z * R % P)
            q = points[i % 4]
            if op == "p":
                p = (R, R, 0)
            if op == "q":
                q = (R, 0, R, 0, 0, 0)
            pairs.extend(p + q)
        yield len(actions), pairs, int(actions.count("+") == actions.count("-"))
