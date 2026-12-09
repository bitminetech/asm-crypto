#!/usr/bin/env python3
"""Bind the staged Fp multiply bodies to all baseline and x86 ADX builds."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_mul_linked_images as binder

IMAGE = binder.ROOT / 'lean/Models/BlsFpMulStandardImage.lean'


def extract(build):
    binder.LEAF = 'crypto_bls_fp_mul_standard'
    binder.LAYOUT = {'arm64': (183, 1824), 'x86_64': (62, 2207), 'riscv64': (243, 2474)}
    _, models = binder.verify(build, 'llvm-nm', 'llvm-objdump', 'ld.lld', 'lld-link', 'ld64.lld')
    binder.LAYOUT = {'x86_64': (62, 2099)}
    _, fast = binder.verify(build, 'llvm-nm', 'llvm-objdump', 'ld.lld', 'lld-link', 'ld64.lld',
                            accelerated=True)
    source = binder.image_source(models).replace('namespace Crypto.BlsFpMul',
                                                  'namespace Crypto.BlsFpMul.Standard', 1)
    source = source.replace('end Crypto.BlsFpMul', 'end Crypto.BlsFpMul.Standard')
    code, delta = fast['x86_64']
    lines = ['', f'def x86ADXModulusOffset : Nat := {delta}',
             'def x86ADXInstructions : List (Array UInt8) := [']
    lines.extend('  #[' + ', '.join(f'0x{b:02x}' for b in insn) + '],' for insn in code[:-1])
    lines.extend(['  #[' + ', '.join(f'0x{b:02x}' for b in code[-1]) + ']', ']', ''])
    return source.replace('end Crypto.BlsFpMul.Standard', '\n'.join(lines) + 'end Crypto.BlsFpMul.Standard')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=binder.ROOT / 'build')
    parser.add_argument('--generate', action='store_true')
    args = parser.parse_args()
    image = extract(args.build)
    if args.generate:
        IMAGE.write_text(image, encoding='utf-8')
    else:
        binder.require(IMAGE.read_text(encoding='utf-8') == image,
                       'staged BLS Fp multiplication images differ from checked source')
    print('PASS staged BLS Fp multiplication images: baseline 7, ADX x86 3')
