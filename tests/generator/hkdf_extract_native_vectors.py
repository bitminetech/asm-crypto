#!/usr/bin/env python3
"""Generate direct ABI vectors for HKDF extract, including scratch effects."""

import hashlib
import hmac
from pathlib import Path
import struct
import sys


def vectors():
    counts = (0, 1, 7, 8, 9, 15, 16, 31, 32, 55, 56, 63, 64, 65, 71, 72, 95,
              96, 119, 120, 127, 128, 129, 257, 511, 512, 513, 1024)
    salt_counts = (0, 1, 7, 8, 31, 32, 63, 64, 65, 95, 120, 128, 129, 255, 511, 1024)
    for trial in range(6150):
        salt_count = salt_counts[trial % len(salt_counts)]
        count = counts[trial // len(salt_counts) % len(counts)]
        salt_offset = 24 + 8 * (trial % 7)
        offset = 24 + 8 * (trial % 5)
        salt = hashlib.shake_256(struct.pack("<Q", 2 * trial)).digest(salt_count)
        message = hashlib.shake_256(struct.pack("<Q", 2 * trial + 1)).digest(count)
        need = 96 + count
        capacity = (8, 95, need - 1, need, need + 1, need + 72)[trial % 6]
        k0 = hashlib.sha256(salt).digest() if salt_count > 64 else salt
        ipad = bytes(byte ^ 0x36 for byte in k0.ljust(64, b"\0"))
        yield struct.pack("<7Q", salt_offset + salt_count + trial % 16, salt_offset, salt_count,
                          offset + count + trial % 17, offset, count, capacity)
        yield salt + message + ipad + hmac.digest(salt, message, "sha256")


if __name__ == "__main__":
    with Path(sys.argv[1]).open("wb") as output:
        output.writelines(vectors())
