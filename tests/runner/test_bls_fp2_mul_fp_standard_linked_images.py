#!/usr/bin/env python3
"""Reject isolated corruptions to the linked Fp2 scalar multiplication paths."""
import argparse
import sys
from tempfile import TemporaryDirectory
from pathlib import Path
import struct
sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_fp2_mul_fp_standard_linked_images as mul
from check_bls_fp2_sub_linked_images import region

def position(data, address):
    header = struct.unpack_from('<HHIQQQIHHHHHH', data, 16)
    for index in range(header[9]):
        pos = header[4] + index * header[8]
        kind, flags, offset, va, _, span, _, _ = struct.unpack_from('<IIQQQQQQ', data, pos)
        if kind == 1 and va <= address < va + span:
            return offset + address - va
    raise ValueError(f'no mapped address {address:#x}')

def case(build, directory, isa, name, symbol, extent, offset, reason):
    baseline = build / ('linux-' + isa) / 'runner'
    mul.inspect(baseline, 'linux', isa, 'llvm-nm', 'llvm-objdump')
    address, _ = region('linux', baseline, isa, symbol, extent, 'llvm-nm')
    data = bytearray(baseline.read_bytes())
    data[position(data, address + offset)] ^= 1
    target = directory / name
    target.write_bytes(data)
    try:
        mul.inspect(target, 'linux', isa, 'llvm-nm', 'llvm-objdump')
    except ValueError as error:
        if reason not in str(error):
            raise
        print(f'{name} rejected: {error}')
    else:
        raise ValueError(f'{name} was accepted')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=mul.ROOT / 'build')
    args = parser.parse_args()
    with TemporaryDirectory() as temporary:
        directory = Path(temporary)
        case(args.build, directory, 'x86_64', 'wrong-child', mul.LEAF, 41, 14, 'unexpected scalar calls')
        case(args.build, directory, 'riscv64', 'wrong-fetch-suffix', mul.LEAF, 46, 46, 'unexpected wrapper return fetch suffix')
        case(args.build, directory, 'arm64', 'wrong-miller-double-arguments', mul.CALLERS[1], mul.CALLER_SIZES['arm64'][1], mul.SETUPS['arm64'][1][0] - 12,
             'wrong crypto_bls_miller_double arguments')
