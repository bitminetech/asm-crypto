#!/usr/bin/env python3
"""Generate direct ABI vectors for the HMAC entry, including scratch effects."""

import hashlib
import hmac
from pathlib import Path
import struct
import sys


def vectors():
    counts = (0, 1, 7, 8, 9, 15, 16, 31, 32, 55, 56, 63, 64, 65, 71, 72, 95,
              96, 119, 120, 127, 128, 129, 257, 511, 512, 513, 1024)
    key_counts = (0, 1, 7, 8, 31, 32, 63, 64, 65, 95, 120, 128, 129, 255, 511, 1024)
    for trial in range(6150):
        key_count = key_counts[trial % len(key_counts)]
        count = counts[trial // len(key_counts) % len(counts)]
        key_offset = 24 + 8 * (trial % 7)
        offset = 24 + 8 * (trial % 5)
        key = hashlib.shake_256(struct.pack("<Q", 2 * trial)).digest(key_count)
        message = hashlib.shake_256(struct.pack("<Q", 2 * trial + 1)).digest(count)
        need = 96 + count
        capacity = (8, 95, need - 1, need, need + 1, need + 72)[trial % 6]
        k0 = hashlib.sha256(key).digest() if key_count > 64 else key
        ipad = bytes(byte ^ 0x36 for byte in k0.ljust(64, b"\0"))
        yield struct.pack("<7Q", key_offset + key_count + trial % 16, key_offset, key_count,
                          offset + count + trial % 17, offset, count, capacity)
        yield key + message + ipad + hmac.digest(key, message, "sha256")


if __name__ == "__main__":
    with Path(sys.argv[1]).open("wb") as output:
        output.writelines(vectors())
