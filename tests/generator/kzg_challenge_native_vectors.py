"""Independent challenge vectors for raw L0 inputs and their SHA-256 digest."""

import hashlib
import random
import sys

MODULUS = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
BLOB_SIZE = 131072


def main():
    rng = random.Random(4844)
    vectors = [
        (bytes(BLOB_SIZE), bytes(48), False),
        (bytes([255]) * BLOB_SIZE, bytes(range(48)), False),
        (rng.randbytes(BLOB_SIZE), rng.randbytes(48), False),
    ]
    overlap_blob = rng.randbytes(BLOB_SIZE)
    vectors.append((overlap_blob, overlap_blob[8:56], True))
    for blob, commitment, overlap in vectors:
        transcript = b"FSBLOBVERIFY_V1_" + (4096).to_bytes(16, "big") + blob + commitment
        digest = hashlib.sha256(transcript).digest()
        encoded = (int.from_bytes(digest, "big") * (1 << 256)) % MODULUS
        sys.stdout.buffer.write(bytes([overlap]) + blob + commitment + digest +
                                encoded.to_bytes(32, "little"))


if __name__ == "__main__":
    main()
