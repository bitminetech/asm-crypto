#!/usr/bin/env python3
"""Reject isolated changes to the Fp6 rotation's target, arguments and fetch suffix."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_fp6_mul_v_standard_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position


def reject(directory, isa, name, symbol, extent, offset, reason):
    original = image.ROOT / 'build' / f'linux-{isa}' / 'runner'
    image.inspect(original, 'linux', isa, 'llvm-nm', 'llvm-objdump')
    address, _ = image.fp2.region('linux', original, isa, symbol, extent, 'llvm-nm')
    data = bytearray(original.read_bytes())
    data[position(data, address + offset)] ^= 1
    mutated = directory / name
    mutated.write_bytes(data)
    try:
        image.inspect(mutated, 'linux', isa, 'llvm-nm', 'llvm-objdump')
    except ValueError as error:
        if reason not in str(error):
            raise
        print(f'PASS rejected {name} mutation')
    else:
        raise ValueError(f'{name}: mutation was accepted')


if __name__ == '__main__':
    with TemporaryDirectory() as scratch:
        directory = Path(scratch)
        reject(directory, 'x86_64', 'wrong-fp2-target', image.LEAF, image.SIZE['x86_64'],
               image.SITE['x86_64'] + 1, 'expected exactly one call to the standard Fp2 wrapper')
        reject(directory, 'arm64', 'wrong-fp2-argument', image.LEAF, image.SIZE['arm64'],
               image.SITE['arm64'] - 4, 'argument bytes differ')
        reject(directory, 'riscv64', 'wrong-return-fetch-suffix', image.LEAF, image.SIZE['riscv64'],
               image.SIZE['riscv64'], 'unexpected Fp6 return-fetch suffix')
        reject(directory, 'arm64', 'wrong-square-result-argument', image.CALLERS[2],
               image.fp6_sub.CALLER_SIZES['arm64'][2],
               image.CALLER_ARGUMENTS['arm64'][2][0][0] - 4, 'argument bytes differ')
