#!/usr/bin/env python3
"""Bind Fp2 subtraction's wrapper, scalar calls and constants on all 13 profiles."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_sub_standard_linked_images as scalar
from check_bls_fp2_sub_linked_images import region, relink
from check_arm64_artifacts import require

ROOT = scalar.ROOT
LEAF = 'crypto_bls_fp2_sub'
CALLER = 'crypto_bls_miller_double'
CALLER_SIZE = {'arm64': 0x2a8, 'x86_64': 0x3d7, 'riscv64': 0x21c}
MODEL = 'lean/Models/BlsFp2SubStandardImage.lean'
SIZE = {'arm64': 64, 'x86_64': 41, 'riscv64': 48}
CALL_SITES = {'arm64': (28, 44), 'x86_64': (13, 31), 'riscv64': (16, 32)}
SUFFIX = bytes.fromhex('0100')
# The call follows setup of D (work + 576), X′ (point + 0), and T (work + 480).
CALLER_SITES = {
    'arm64': (0x1f8, bytes.fromhex('c002099181020091c2820791'), 4),
    'x86_64': (0x28f, bytes.fromhex('498dbd40020000488d7500498d95e0010000'), 5),
    'riscv64': (0x190, bytes.fromhex('13050a24ca8513060a1e'), 4),
}


def call_target(insn, pc, isa):
    if isa == 'x86_64':
        if len(insn) == 5 and insn[0] == 0xe8:
            return pc + 5 + int.from_bytes(insn[1:], 'little', signed=True)
    elif len(insn) == 4:
        word = int.from_bytes(insn, 'little')
        if isa == 'arm64' and word >> 26 == 0b100101:
            return pc + 4 * scalar.signed(word & ((1 << 26) - 1), 26)
        if isa == 'riscv64' and word & 0xfff == 0xef:
            delta = ((word >> 31) << 20) | (word & 0xff000) | (((word >> 20) & 1) << 11)
            delta |= ((word >> 21) & 0x3ff) << 1
            return pc + scalar.signed(delta, 21)
    return None


def inspect(path, os_name, isa, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZE[isa], nm)
    child, _ = region(os_name, path, isa, scalar.LEAF, scalar.LAYOUT[isa][1], nm)
    code = scalar.chunks(path, entry, raw, isa, objdump)
    offset = 0
    observed = []
    for insn in code:
        target = call_target(insn, entry + offset, isa)
        if target is not None:
            require(target == child, f'{path}: wrong scalar target at Fp2 offset {offset}')
            observed.append(offset)
        offset += len(insn)
    require(tuple(observed) == CALL_SITES[isa], f'{path}: expected two scalar call sites')
    if isa == 'riscv64':
        require(scalar.elf_executable_bytes(path, entry + len(raw), 2) == SUFFIX,
                f'{path}: unexpected compressed-return fetch suffix')
    return code, child - entry


def inspect_caller(path, os_name, isa, nm):
    site, argument_setup, call_size = CALLER_SITES[isa]
    entry, raw = region(os_name, path, isa, CALLER, CALLER_SIZE[isa], nm)
    target, _ = region(os_name, path, isa, LEAF, SIZE[isa], nm)
    require(raw[site - len(argument_setup):site] == argument_setup,
            f'{path}: Miller doubling does not prepare the standard Fp2 arguments')
    require(call_target(raw[site:site + call_size], entry + site, isa) == target,
            f'{path}: Miller doubling does not call the standard Fp2 subtraction')
    return scalar.binder.sha256(raw[site - len(argument_setup):]), target - entry


def object_provenance(obj, os_name, isa, code, nm, objdump):
    binder = scalar.binder
    section = '__text' if os_name == 'macos' else '.text'
    entry, _ = binder.symbol(obj, nm, leaf=LEAF)
    text = bytes(binder.object_text(objdump, obj, section))
    size = SIZE[isa] + (8 if isa == 'riscv64' else 0)
    raw = text[entry:entry + size]
    require(len(raw) == size, f'{obj}: short Fp2 subtraction object symbol')
    relocations = scalar.relocs_at(obj, entry, size, section, objdump)
    linked = b''.join(code)
    if isa == 'riscv64':
        object_sites = (16, 36)
        expected = [(site, kind, target) for site in object_sites
                    for kind, target in [('R_RISCV_CALL_PLT', scalar.LEAF), ('R_RISCV_RELAX', '*ABS*')]]
        require(relocations == expected, f'{obj}: invalid scalar-call relocation')
        cursor = linked_cursor = 0
        for site, linked_site in zip(object_sites, CALL_SITES[isa]):
            require(raw[cursor:site] == linked[linked_cursor:linked_site],
                    f'{obj}: linked code changed outside scalar-call relaxation')
            require(raw[site:site + 8] == bytes.fromhex('97000000e7800000'),
                    f'{obj}: invalid unrelaxed scalar call')
            cursor, linked_cursor = site + 8, linked_site + 4
        require(raw[cursor:] == linked[linked_cursor:] and text[entry + size:entry + size + 2] == SUFFIX,
                f'{obj}: epilogue or compressed-return fetch suffix differs')
    elif isa == 'arm64' and os_name == 'windows':
        expected = [(site, 'IMAGE_REL_ARM64_BRANCH26', scalar.LEAF) for site in CALL_SITES[isa]]
        require(relocations == expected, f'{obj}: invalid scalar-call relocation')
        for site in CALL_SITES[isa]:
            require(raw[site:site + 4] == bytes.fromhex('00000094'), f'{obj}: invalid BL addend')
            linked = linked[:site] + bytes.fromhex('00000094') + linked[site + 4:]
        require(raw == linked, f'{obj}: code differs outside the branch relocations')
    elif isa == 'x86_64' and os_name != 'linux':
        kind = 'X86_64_RELOC_BRANCH' if os_name == 'macos' else 'IMAGE_REL_AMD64_REL32'
        expected = [(site + 1, kind, scalar.LEAF) for site in CALL_SITES[isa]]
        if relocations:
            require(sorted(relocations) == expected, f'{obj}: invalid scalar-call relocation')
            for site in CALL_SITES[isa]:
                require(raw[site:site + 5] == b'\xe8' + bytes(4), f'{obj}: invalid branch addend')
                linked = linked[:site + 1] + bytes(4) + linked[site + 5:]
        require(raw == linked, f'{obj}: unexpected change between object and link')
    else:
        require(not relocations and raw == linked, f'{obj}: unexpected object/linked mismatch')


def verify(build, nm, objdump, lld, lld_link, ld64):
    outputs = {}
    models = {}
    with TemporaryDirectory() as scratch:
        for sha in (False, True):
            scalar_receipts, _ = scalar.verify(build, nm, objdump, lld, lld_link, ld64, accelerated=sha)
            for target, receipt in scalar_receipts.items():
                os_name, isa = target.split('-', 1)
                name = target + ('-sha' if sha else '')
                member = 'bls12381x.o' if sha and isa == 'x86_64' else 'bls12381.o'
                obj = build / target / member
                archive = build / target / ('libasm-crypto-sha.a' if sha else 'libasm-crypto.a')
                export = ('_' if os_name == 'macos' else '') + scalar.EXPORTED
                probe = Path(scratch) / name
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                code, delta = inspect(probe, os_name, isa, nm, objdump)
                caller = inspect_caller(probe, os_name, isa, nm)
                object_provenance(obj, os_name, isa, code, nm, objdump)
                if os_name != 'macos':
                    runner = 'runner' + ('-sha' if sha else '') + ('.exe' if os_name == 'windows' else '')
                    require(inspect(build / target / runner, os_name, isa, nm, objdump) == (code, delta),
                            f'{name}: production runner differs from relinked probe')
                    require(inspect_caller(build / target / runner, os_name, isa, nm) == caller,
                            f'{name}: production Miller call differs from relinked probe')
                key = isa + ('-sha' if sha and isa == 'x86_64' else '')
                require(models.setdefault(key, (code, delta)) == (code, delta),
                        f'{name}: linked Fp2 code or scalar target placement differs')
                outputs[name] = {
                    'scalar_binding': receipt,
                    'wrapper_sha256': scalar.binder.sha256(b''.join(code)),
                    'link_sha256': scalar.binder.sha256(probe.read_bytes()),
                    'scalar_delta': delta,
                    'call_sites': CALL_SITES[isa],
                    'production_call': {
                        'caller': CALLER,
                        'site': CALLER_SITES[isa][0],
                        'arguments_and_branch_sha256': caller[0],
                        'target_delta': caller[1],
                    },
                    **({'wrapper_return_fetch_suffix': SUFFIX.hex()} if isa == 'riscv64' else {}),
                }
    return outputs, models


def image_source(models):
    lines = ['namespace Crypto.BlsFp2SubStandard.Image']
    names = {'arm64': 'arm64', 'x86_64': 'x86', 'x86_64-sha': 'x86Sha', 'riscv64': 'riscv'}
    for key, name in names.items():
        code, delta = models[key]
        lines += ['', f'def {name}ScalarDelta : Int := {delta}',
                  f'def {name}Instructions : List (Array UInt8) := [']
        for instr in code:
            lines.append('  #[' + ', '.join(f'0x{b:02x}' for b in instr) + '],')
        lines.append(']')
    lines += ['', 'def riscvReturnFetchSuffix : Array UInt8 := #[0x01, 0x00]', '',
              'end Crypto.BlsFp2SubStandard.Image', '']
    return '\n'.join(lines)


def check(build, nm, root, *, objdump='llvm-objdump', lld='ld.lld', lld_link='lld-link', ld64='ld64.lld'):
    receipts, models = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / MODEL).read_text(encoding='utf-8') == image_source(models),
            'Fp2 subtraction linked code differs from the Lean image')
    return receipts


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit-lean', action='store_true')
    args = parser.parse_args()
    if args.emit_lean:
        _, extracted = verify(ROOT / 'build', 'llvm-nm', 'llvm-objdump', 'ld.lld', 'lld-link', 'ld64.lld')
        print(image_source(extracted), end='')
    else:
        print(json.dumps(check(ROOT / 'build', 'llvm-nm', ROOT), indent=2, sort_keys=True))
