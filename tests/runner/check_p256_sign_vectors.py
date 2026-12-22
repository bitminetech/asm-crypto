#!/usr/bin/env python3
"""Extract the signing and verification records from the pinned CRYPTOV2 suites."""
import argparse
from io import BytesIO
from pathlib import Path
from struct import unpack


def records(path):
    data = BytesIO(path.read_bytes())

    def read(size):
        result = data.read(size)
        if len(result) != size:
            raise ValueError(f"{path}: truncated record")
        return result

    def word():
        return unpack("<Q", read(8))[0]

    def blob():
        return read(word())

    if read(8) != b"CRYPTOV2":
        raise ValueError(f"{path}: invalid header")
    for _ in range(word()):
        kind = word()
        name = blob().decode()
        sizes = {13: 105, 14: 136, 15: 177}
        if kind not in sizes:
            raise ValueError(f"{path}: unexpected record {kind} ({name})")
        body = read(sizes[kind])
        if kind in (14, 15):
            yield kind, name, body
    if data.read(1):
        raise ValueError(f"{path}: trailing data")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for kind, label in [(14, "sign"), (15, "verify")]:
        cases = [(name, body) for suite in ("p256-generated", "p256-rfc6979", "p256-cavp", "p256-wycheproof")
                 for tag, name, body in records(args.vectors / (suite + ".bin")) if kind == tag]
        if sum(name.startswith("rfc6979/A.2.5/") for name, _ in cases) != 2:
            raise ValueError("missing P-256 RFC 6979 records")
        (args.output / (label + ".bin")).write_bytes(b"".join(body for _, body in cases))
        print(f"{len(cases)} {label} records")
