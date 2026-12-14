#!/usr/bin/env python3
"""Bind Fp2 multiplication by 1 + u's wrapper, scalar calls and constants on all 13 profiles."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_sub_standard_linked_images as scalar
import check_bls_fp_add_standard_linked_images as addition
from check_bls_fp2_sub_linked_images import region, relink
from check_arm64_artifacts import require

ROOT = scalar.ROOT
LEAF = 'crypto_bls_fp2_mul_nr'
CALLER = 'crypto_bls_fp6_mul'
CALLER_SIZE = {'arm64': 0x1b8, 'x86_64': 0x245, 'riscv64': 0x16e}
MODEL = 'lean/Models/BlsFp2MulNrStandardImage.lean'
SIZE = {'arm64': 72, 'x86_64': 47, 'riscv64': 50}
CALL_SITES = {'arm64': (36, 52), 'x86_64': (20, 37), 'riscv64': (22, 34)}
SUFFIX = bytes.fromhex('0100')
# First result[0] to M6_S, then M6_T2 to M6_U.
FIRST_CALLER_SITES = {
    'arm64': (0xb4, bytes.fromhex('60020091e1830491'), 4),
    'x86_64': (0xdc, bytes.fromhex('488d3b488db42420010000'), 5),
    'riscv64': (0x98, bytes.fromhex('26850c12'), 4),
}
# Fp6 multiplication passes M6_T2 (sp + 192) and M6_U (sp + 384).
CALLER_SITES = {
    'arm64': (0x120, bytes.fromhex('e0030391e1030691'), 4),
    'x86_64': (0x178, bytes.fromhex('488dbc24c0000000488db42480010000'), 5),
    'riscv64': (0xe4, bytes.fromhex('88010c03'), 4),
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
    children = [region(os_name, path, isa, module.LEAF, module.LAYOUT[isa][1], nm)[0]
                for module in (scalar, addition)]
    code = scalar.chunks(path, entry, raw, isa, objdump)
    offset = 0
    observed = []
    for insn in code:
        target = call_target(insn, entry + offset, isa)
        if target is not None:
            require(len(observed) < 2 and target == children[len(observed)],
                    f'{path}: wrong scalar target at Fp2 offset {offset}')
            observed.append(offset)
        offset += len(insn)
    require(tuple(observed) == CALL_SITES[isa], f'{path}: expected two scalar call sites')
    if isa == 'riscv64':
        require(scalar.elf_executable_bytes(path, entry + len(raw), 2) == SUFFIX,
                f'{path}: unexpected compressed-return fetch suffix')
    return code, tuple(child - entry for child in children)


def inspect_caller(path, os_name, isa, nm):
    entry, raw = region(os_name, path, isa, CALLER, CALLER_SIZE[isa], nm)
    target, _ = region(os_name, path, isa, LEAF, SIZE[isa], nm)
    for site, argument_setup, call_size in (FIRST_CALLER_SITES[isa], CALLER_SITES[isa]):
        require(raw[site - len(argument_setup):site] == argument_setup,
                f'{path}: Fp6 multiplication does not prepare the standard Fp2 arguments')
        require(call_target(raw[site:site + call_size], entry + site, isa) == target,
                f'{path}: Fp6 multiplication does not call the standard Fp2 multiplication by 1 + u')
    return scalar.binder.sha256(raw), target - entry


def object_provenance(obj, os_name, isa, code, nm, objdump):
    binder = scalar.binder
    section = '__text' if os_name == 'macos' else '.text'
    entry, _ = binder.symbol(obj, nm, leaf=LEAF)
    text = bytes(binder.object_text(objdump, obj, section))
    size = SIZE[isa] + (8 if isa == 'riscv64' else 0)
    raw = text[entry:entry + size]
    require(len(raw) == size, f'{obj}: short Fp2 multiplication by 1 + u object symbol')
    relocations = scalar.relocs_at(obj, entry, size, section, objdump)
    linked = b''.join(code)
    if isa == 'riscv64':
        object_sites = (22, 38)
        expected = [(site, kind, target) for site, child in zip(object_sites, (scalar.LEAF, addition.LEAF))
                    for kind, target in [('R_RISCV_CALL_PLT', child), ('R_RISCV_RELAX', '*ABS*')]]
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
        expected = [(site, 'IMAGE_REL_ARM64_BRANCH26', child)
                    for site, child in zip(CALL_SITES[isa], (scalar.LEAF, addition.LEAF))]
        require(relocations == expected, f'{obj}: invalid scalar-call relocation')
        for site in CALL_SITES[isa]:
            require(raw[site:site + 4] == bytes.fromhex('00000094'), f'{obj}: invalid BL addend')
            linked = linked[:site] + bytes.fromhex('00000094') + linked[site + 4:]
        require(raw == linked, f'{obj}: code differs outside the branch relocations')
    elif isa == 'x86_64' and os_name != 'linux':
        kind = 'X86_64_RELOC_BRANCH' if os_name == 'macos' else 'IMAGE_REL_AMD64_REL32'
        expected = [(site + 1, kind, child)
                    for site, child in zip(CALL_SITES[isa], (scalar.LEAF, addition.LEAF))]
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
            addition_receipts, _ = addition.verify(build, nm, objdump, lld, lld_link, ld64, accelerated=sha)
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
                            f'{name}: production Fp6 call differs from relinked probe')
                key = isa + ('-sha' if sha and isa == 'x86_64' else '')
                require(models.setdefault(key, (code, delta)) == (code, delta),
                        f'{name}: linked Fp2 code or scalar target placement differs')
                outputs[name] = {
                    'scalar_subtraction_binding': receipt,
                    'scalar_addition_binding': addition_receipts[target],
                    'wrapper_sha256': scalar.binder.sha256(b''.join(code)),
                    'link_sha256': scalar.binder.sha256(probe.read_bytes()),
                    'scalar_subtraction_delta': delta[0],
                    'scalar_addition_delta': delta[1],
                    'call_sites': CALL_SITES[isa],
                    'production_call': {
                        'caller': CALLER,
                        'site': CALLER_SITES[isa][0],
                        'first_site': FIRST_CALLER_SITES[isa][0],
                        'arguments_and_branch_sha256': caller[0],
                        'target_delta': caller[1],
                    },
                    **({'wrapper_return_fetch_suffix': SUFFIX.hex()} if isa == 'riscv64' else {}),
                }
    return outputs, models


def image_source(models):
    lines = ['namespace Crypto.BlsFp2MulNrStandard.Image']
    names = {'arm64': 'arm64', 'x86_64': 'x86', 'x86_64-sha': 'x86Sha', 'riscv64': 'riscv'}
    for key, name in names.items():
        code, delta = models[key]
        lines += ['', f'def {name}SubDelta : Int := {delta[0]}',
                  f'def {name}AddDelta : Int := {delta[1]}',
                  f'def {name}Instructions : List (Array UInt8) := [']
        for instr in code:
            lines.append('  #[' + ', '.join(f'0x{b:02x}' for b in instr) + '],')
        lines.append(']')
    lines += ['', 'def riscvReturnFetchSuffix : Array UInt8 := #[0x01, 0x00]', '',
              'end Crypto.BlsFp2MulNrStandard.Image', '']
    return '\n'.join(lines)


def check(build, nm, root, *, objdump='llvm-objdump', lld='ld.lld', lld_link='lld-link', ld64='ld64.lld'):
    receipts, models = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / MODEL).read_text(encoding='utf-8') == image_source(models),
            'Fp2 multiplication by 1 + u linked code differs from the Lean image')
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
