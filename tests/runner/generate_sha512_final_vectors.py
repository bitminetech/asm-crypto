"""Generate SHA-512 streaming finalization boundary cases with hashlib."""
import hashlib
from pathlib import Path
import struct
import sys

messages = [b"", b"abc", b"a" * 1_000_000]
messages.extend(bytes((19 * index + size) % 256 for index in range(size)) for size in range(384))
wire = bytearray(b"CRYPTOV2")
wire += struct.pack("<Q", len(messages))
for index, message in enumerate(messages):
    label = f"final-stdlib-{index}-{len(message)}".encode()
    wire += struct.pack("<QQ", 17, len(label)) + label
    wire += struct.pack("<Q", len(message)) + message
    wire += hashlib.sha512(message).digest()
Path(sys.argv[1]).write_bytes(wire)
