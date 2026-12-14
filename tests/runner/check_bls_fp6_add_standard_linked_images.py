#!/usr/bin/env python3
"""Bind Fp6 addition's wrapper, Fp2 calls and transitive images on all 13 profiles."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_add_standard_linked_images as scalar
import check_bls_fp2_add_standard_linked_images as fp2
from check_bls_fp2_add_linked_images import region, relink
from check_arm64_artifacts import require

ROOT = scalar.ROOT
LEAF = 'crypto_bls_fp6_add'
MODEL = 'lean/Models/BlsFp6AddStandardImage.lean'
SIZE = {'arm64': 80, 'x86_64': 68, 'riscv64': 64}
CALL_SITES = {'arm64': (28, 44, 60), 'x86_64': (13, 31, 58), 'riscv64': (16, 32, 48)}
SUFFIX = bytes.fromhex('0100')

CALLERS = ('crypto_bls_fp12_mul', 'crypto_bls_fp12_square', 'crypto_bls_fp12_mul_line')
CALLER_SIZES = {
    'x86_64': (0xfd, 0xdf, 0x377),
    'arm64': (0xdc, 0xd4, 0x258),
    'riscv64': (0xd6, 0xd8, 0x234),
}
CALLER_ARGUMENTS = {
    'x86_64': (
        ((0x5a, '488d7d00488db520010000488d942440020000'),
         (0x73, '498d3c24498db42420010000488d942460030000'),
         (0xe4, '488d3c24488db42460030000488d13'),),
        ((0x3e, '488d7d00488db520010000488d942420010000'),
         (0x60, '488d7d00488d33488d9320010000'),
         (0xc6, '488d3c24488d3424488d9320010000')),
        ((0x1aa, '488d3b488db320010000488d942440020000'),
         (0x360, '4889e7488db42440020000488d13')),
    ),
    'arm64': (
        ((0x58, '8002009181820491e2030991'),
         (0x68, 'a0020091a1820491e2830d91'),
         (0xb4, 'e0030091e1830d9162020091'),),
        ((0x44, '8002009181820491e2830491'),
         (0x60, '800200916102009162820491'),
         (0xac, 'e0030091e103009162820491')),
        ((0x12c, '6002009161820491e2030991'),
         (0x234, 'e0030091e103099162020091')),
    ),
    'riscv64': (
        ((0x5a, '4a85930509129004'),
         (0x66, '4e85938509129016'),
         (0x98, '0a858c162686'),),
        ((0x4c, '4a85930509121012'),
         (0x62, '4a85a68513860412'),
         (0x9a, '0a858a8513860412')),
        ((0x118, '2685938504129004'), (0x1f2, '0a858c042686')),
    ),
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
    child, _ = region(os_name, path, isa, fp2.LEAF, fp2.SIZE[isa], nm)
    code = scalar.chunks(path, entry, raw, isa, objdump)
    offset = 0
    observed = []
    for insn in code:
        target = call_target(insn, entry + offset, isa)
        if target is not None:
            require(target == child, f'{path}: wrong Fp2 target at Fp2 offset {offset}')
            observed.append(offset)
        offset += len(insn)
    require(tuple(observed) == CALL_SITES[isa], f'{path}: expected three Fp2 call sites')
    if isa == 'riscv64':
        require(scalar.elf_executable_bytes(path, entry + len(raw), 2) == SUFFIX,
                f'{path}: unexpected compressed-return fetch suffix')
    return code, child - entry


def callers(path, os_name, isa, nm, objdump):
    entry, _ = region(os_name, path, isa, LEAF, SIZE[isa], nm)
    bound = {}
    for symbol, size, expected in zip(CALLERS, CALLER_SIZES[isa], CALLER_ARGUMENTS[isa], strict=True):
        base, raw = region(os_name, path, isa, symbol, size, nm)
        offset = 0
        sites = []
        for insn in scalar.chunks(path, base, raw, isa, objdump):
            if call_target(insn, base + offset, isa) == entry:
                sites.append(offset)
            offset += len(insn)
        require(sites == [site for site, _ in expected], f'{path}: wrong Fp6 calls from {symbol}')
        for site, arguments in expected:
            encoded = bytes.fromhex(arguments)
            require(raw[site-len(encoded):site] == encoded,
                    f'{path}: wrong {symbol} arguments at {site:#x}')
        bound[symbol] = {'call_sites': sites, 'entry_delta': entry - base,
                         'code_sha256': scalar.binder.sha256(raw)}
    return bound


def object_provenance(obj, os_name, isa, code, nm, objdump):
    binder = scalar.binder
    section = '__text' if os_name == 'macos' else '.text'
    entry, _ = binder.symbol(obj, nm, leaf=LEAF)
    text = bytes(binder.object_text(objdump, obj, section))
    size = SIZE[isa] + (12 if isa == 'riscv64' else 0)
    raw = text[entry:entry + size]
    require(len(raw) == size, f'{obj}: short Fp6 addition object symbol')
    relocations = scalar.relocs_at(obj, entry, size, section, objdump)
    linked = b''.join(code)
    if isa == 'riscv64':
        object_sites = (16, 36, 56)
        expected = [(site, kind, target) for site in object_sites
                    for kind, target in [('R_RISCV_CALL_PLT', fp2.LEAF), ('R_RISCV_RELAX', '*ABS*')]]
        require(relocations == expected, f'{obj}: invalid Fp2-call relocation')
        cursor = linked_cursor = 0
        for site, linked_site in zip(object_sites, CALL_SITES[isa]):
            require(raw[cursor:site] == linked[linked_cursor:linked_site],
                    f'{obj}: linked code changed outside Fp2-call relaxation')
            require(raw[site:site + 8] == bytes.fromhex('97000000e7800000'),
                    f'{obj}: invalid unrelaxed Fp2 call')
            cursor, linked_cursor = site + 8, linked_site + 4
        require(raw[cursor:] == linked[linked_cursor:] and text[entry + size:entry + size + 2] == SUFFIX,
                f'{obj}: epilogue or compressed-return fetch suffix differs')
    elif isa == 'arm64' and os_name == 'windows':
        expected = [(site, 'IMAGE_REL_ARM64_BRANCH26', fp2.LEAF) for site in CALL_SITES[isa]]
        require(relocations == expected, f'{obj}: invalid Fp2-call relocation')
        for site in CALL_SITES[isa]:
            require(raw[site:site + 4] == bytes.fromhex('00000094'), f'{obj}: invalid BL addend')
            linked = linked[:site] + bytes.fromhex('00000094') + linked[site + 4:]
        require(raw == linked, f'{obj}: code differs outside the branch relocations')
    elif isa == 'x86_64' and os_name != 'linux':
        kind = 'X86_64_RELOC_BRANCH' if os_name == 'macos' else 'IMAGE_REL_AMD64_REL32'
        expected = [(site + 1, kind, fp2.LEAF) for site in CALL_SITES[isa]]
        if relocations:
            require(sorted(relocations) == expected, f'{obj}: invalid Fp2-call relocation')
            for site in CALL_SITES[isa]:
                require(raw[site:site + 5] == b'\xe8' + bytes(4), f'{obj}: invalid branch addend')
                linked = linked[:site + 1] + bytes(4) + linked[site + 5:]
        require(raw == linked, f'{obj}: unexpected change between object and link')
    else:
        require(not relocations and raw == linked, f'{obj}: unexpected object/linked mismatch')


def verify(build, nm, objdump, lld, lld_link, ld64, root=ROOT):
    outputs = {}
    models = {}
    child_receipts = fp2.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    with TemporaryDirectory() as scratch:
        for sha in (False, True):
            scalar_receipts = {target.removesuffix('-sha'): receipt for target, receipt in child_receipts.items()
                               if target.endswith('-sha') == sha}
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
                references = callers(probe, os_name, isa, nm, objdump)
                object_provenance(obj, os_name, isa, code, nm, objdump)
                if os_name != 'macos':
                    runner = 'runner' + ('-sha' if sha else '') + ('.exe' if os_name == 'windows' else '')
                    runner = build / target / runner
                    require(inspect(runner, os_name, isa, nm, objdump) == (code, delta),
                            f'{name}: production runner differs from relinked probe')
                    require(callers(runner, os_name, isa, nm, objdump) == references,
                            f'{name}: production callers differ from relinked probe')
                key = isa + ('-sha' if sha and isa == 'x86_64' else '')
                require(models.setdefault(key, (code, delta)) == (code, delta),
                        f'{name}: linked Fp2 code or Fp2 target placement differs')
                outputs[name] = {
                    'fp2_binding': receipt,
                    'callers': references,
                    'wrapper_sha256': scalar.binder.sha256(b''.join(code)),
                    'link_sha256': scalar.binder.sha256(probe.read_bytes()),
                    'fp2_delta': delta,
                    'call_sites': list(CALL_SITES[isa]),
                    **({'wrapper_return_fetch_suffix': SUFFIX.hex()} if isa == 'riscv64' else {}),
                }
    return json.loads(json.dumps(outputs)), models


def image_source(models):
    lines = ['namespace Crypto.BlsFp6AddStandard.Image']
    names = {'arm64': 'arm64', 'x86_64': 'x86', 'x86_64-sha': 'x86Sha', 'riscv64': 'riscv'}
    for key, name in names.items():
        code, delta = models[key]
        lines += ['', f'def {name}ChildDelta : Int := {delta}',
                  f'def {name}Instructions : List (Array UInt8) := [']
        for instr in code:
            lines.append('  #[' + ', '.join(f'0x{b:02x}' for b in instr) + '],')
        lines.append(']')
    lines += ['', 'def riscvReturnFetchSuffix : Array UInt8 := #[0x01, 0x00]', '',
              'end Crypto.BlsFp6AddStandard.Image', '']
    return '\n'.join(lines)


def check(build, nm, root, *, objdump='llvm-objdump', lld='ld.lld', lld_link='lld-link', ld64='ld64.lld'):
    receipts, models = verify(build, nm, objdump, lld, lld_link, ld64, root)
    require((root / MODEL).read_text(encoding='utf-8') == image_source(models),
            'Fp6 addition linked code differs from the Lean image')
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
