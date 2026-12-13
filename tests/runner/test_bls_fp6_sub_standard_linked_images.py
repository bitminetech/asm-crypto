#!/usr/bin/env python3
"""Reject isolated corruptions to Fp6 subtraction's child calls and caller arguments."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_fp6_sub_standard_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position


def reject(directory, isa, name, symbol, extent, offset, inspect, reason):
    original = image.ROOT / 'build' / f'linux-{isa}' / 'runner'
    inspect(original, 'linux', isa, 'llvm-nm', 'llvm-objdump')
    address, _ = image.region('linux', original, isa, symbol, extent, 'llvm-nm')
    data = bytearray(original.read_bytes())
    data[position(data, address + offset)] ^= 1
    mutated = directory / name
    mutated.write_bytes(data)
    try:
        inspect(mutated, 'linux', isa, 'llvm-nm', 'llvm-objdump')
    except ValueError as error:
        if reason not in str(error):
            raise
        print(f'{name} rejected: {error}')
    else:
        raise ValueError(f'{name}: mutation was accepted')


if __name__ == '__main__':
    with TemporaryDirectory() as scratch:
        directory = Path(scratch)
        reject(directory, 'x86_64', 'wrong-fp2-target', image.LEAF, image.SIZE['x86_64'],
               14, image.inspect, 'wrong Fp2 target')
        reject(directory, 'riscv64', 'wrong-return-fetch-suffix', image.LEAF, image.SIZE['riscv64'],
               image.SIZE['riscv64'], image.inspect, 'unexpected compressed-return fetch suffix')
        reject(directory, 'arm64', 'wrong-square-result-argument', image.CALLERS[2],
               image.CALLER_SIZES['arm64'][2], image.CALLER_ARGUMENTS['arm64'][2][0][0] - 4, image.callers, 'wrong crypto_bls_fp12_square arguments')
