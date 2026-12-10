#!/usr/bin/env python3
"""Bind the private Fp multiplication entry to all 13 build profiles."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_mul_linked_images as binder

IMAGE = binder.ROOT / 'lean/Models/BlsFpMulStandardImage.lean'


LEAF = 'crypto_bls_fp_mul_standard'
LAYOUT = {'arm64': (183, 1824), 'x86_64': (62, 2207), 'riscv64': (243, 2474)}
ACCELERATED_LAYOUT = {'arm64': LAYOUT['arm64'], 'x86_64': (62, 2099)}


def _extract(build, nm):
    tools = (nm, 'llvm-objdump', 'ld.lld', 'lld-link', 'ld64.lld')
    baseline, models = binder.verify(build, *tools, leaf=LEAF, layout=LAYOUT)
    accelerated, fast = binder.verify(build, *tools, leaf=LEAF, layout=ACCELERATED_LAYOUT,
                                      accelerated=True, accelerated_arm=True)
    binder.require(fast['arm64'] == models['arm64'],
                   'accelerated ARM64 must use the same field multiplication model')
    receipt = baseline | {target + '-sha': proof for target, proof in accelerated.items()}
    source = binder.image_source(models).replace('namespace Crypto.BlsFpMul',
                                                  'namespace Crypto.BlsFpMul.Standard', 1)
    source = source.replace('end Crypto.BlsFpMul', 'end Crypto.BlsFpMul.Standard')
    code, delta = fast['x86_64']
    lines = ['', f'def x86ADXModulusOffset : Nat := {delta}',
             'def x86ADXInstructions : List (Array UInt8) := [']
    lines.extend('  #[' + ', '.join(f'0x{b:02x}' for b in insn) + '],' for insn in code[:-1])
    lines.extend(['  #[' + ', '.join(f'0x{b:02x}' for b in code[-1]) + ']', ']', ''])
    return receipt, source.replace('end Crypto.BlsFpMul.Standard', '\n'.join(lines) + 'end Crypto.BlsFpMul.Standard')


def extract(build, nm='llvm-nm'):
    """Return the checked Lean image text for linked callers."""
    _, image = _extract(build, nm)
    return image


def check(build, nm, root):
    receipt, image = _extract(build, nm)
    binder.require((root / IMAGE.relative_to(binder.ROOT)).read_text(encoding='utf-8') == image,
                   'standard BLS Fp multiplication images differ from checked source')
    return receipt


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=binder.ROOT / 'build')
    parser.add_argument('--generate', action='store_true')
    args = parser.parse_args()
    if args.generate:
        IMAGE.write_text(extract(args.build), encoding='utf-8')
    else:
        print(json.dumps(check(args.build, 'llvm-nm', binder.ROOT), indent=2, sort_keys=True))
