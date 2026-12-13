#!/usr/bin/env python3
"""Generate independent RFC 5869 expansion and scratch vectors."""

import hashlib
import hmac
from itertools import product
from pathlib import Path
import struct
import sys


def vectors():
    lengths = (0, 1, 7, 8, 23, 31, 32, 33, 63, 64, 65, 255, 256, 8159, 8160, 8161, 2**64 - 1)
    keys = (0, 1, 31, 32, 63, 64, 65, 127, 128, 1024)
    infos = (0, 1, 7, 8, 9, 31, 32, 55, 56, 63, 64, 65, 71, 72, 127, 128, 257, 1024)
    for trial, (length, key_size, variant) in enumerate(product(lengths, keys, range(6))):
        info_size = infos[(trial // 6 + trial) % len(infos)]
        key = hashlib.shake_256(struct.pack("<Q", 2 * trial)).digest(key_size)
        info = hashlib.shake_256(struct.pack("<Q", 2 * trial + 1)).digest(info_size)
        key_offset = 24 + 8 * (trial % 7)
        info_offset = 24 + 8 * (trial % 5)
        scratch_need = 129 + info_size
        output_need = 24 + min(length, 8160)
        scratch, output = (
            (scratch_need, output_need),
            (scratch_need - 1, output_need + 17),
            (scratch_need + 31, max(8, output_need - 1)),
            (scratch_need + 19, output_need + 33),
            (8, 8),
            (128, 23),
        )[variant]
        yield struct.pack("<9Q", key_offset + key_size + trial % 16, key_offset, key_size,
                          info_offset + info_size + trial % 17, info_offset, info_size,
                          length, scratch, output)
        yield key + info
        if length > 8160 or scratch < scratch_need or output < output_need:
            continue
        k0 = hashlib.sha256(key).digest() if key_size > 64 else key
        ipad = bytes(byte ^ 0x36 for byte in k0.ljust(64, b"\0"))
        previous = b""
        blocks = []
        for counter in range(1, (length + 31) // 32 + 1):
            final_body = ipad + previous + info + bytes([counter])
            previous = hmac.digest(key, previous + info + bytes([counter]), "sha256")
            blocks.append(previous)
        yield b"".join(blocks)[:length]
        if length:
            yield final_body


if __name__ == "__main__":
    with Path(sys.argv[1]).open("wb") as output:
        output.writelines(vectors())
