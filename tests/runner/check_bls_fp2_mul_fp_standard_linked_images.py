#!/usr/bin/env python3
"""Bind the standard Fp2-by-Fp wrapper, its scalar multiplication, and five callers."""
import argparse
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_fp_mul_standard_images as scalar
import check_bls_fp_sub_linked_images as instructions
import check_bls_fp_pow_linked_images as literals
from check_bls_fp_mul_linked_images import P
import check_bls_fp2_mul_fp_linked_images as legacy
from check_bls_fp2_sub_linked_images import region, relink
from check_arm64_artifacts import require

ROOT = legacy.ROOT
BINDER = legacy.BINDER
LEAF = legacy.LEAF
MODEL = 'lean/Models/BlsFp2MulFpStandardImage.lean'
SIZES = {'arm64': 64, 'x86_64': 41, 'riscv64': 46}
SITES = {'arm64': (28, 44), 'x86_64': (13, 31), 'riscv64': (16, 30)}
SUFFIX = b'\x01\x00'
PSI2_SCALAR = (pow(pow(2, (P - 1) // 3, P), -1, P) * 2**384 % P).to_bytes(48, "little")
CALLERS = ('crypto_bls_psi2', 'crypto_bls_miller_double', 'crypto_bls_miller_add')
CALLER_SIZES = {'arm64': (0x184, 0x2a8, 0x19c), 'x86_64': (0x1a2, 0x3d7, 0x1fd),
                'riscv64': (0xea, 0x21c, 0x14a)}
SETUPS = {
    'arm64': (
        (0x94, 'e00300912131041062020391'),
        (0xc0, 'c0820791a1020091c2020691'), (0x10c, 'c0820791a1c2009162020391'),
        (0xdc, 'e0020691c1020091e2820191'), (0xf8, 'e0820791c1c2009162020391')),
    'x86_64': (
        (0x9c, '488d3c24488d3573a30000488d93c0000000'),
        (0xe5, '498dbde0010000498d3424498d9580010000'), (0x152, '498dbde0010000498d742430488d93c0000000'),
        (0x100, '498dbe80010000498d7500498d5660'), (0x124, '498dbee0010000498d7530488d93c0000000')),
    'riscv64': (
        (0x54, '0a8597750000938505c81386040c'),
        (0xa0, '13050a1ece8513060a18'), (0xec, '13050a1e938509031386040c'),
        (0xb8, '13850a18d28513860a06'), (0xd4, '13850a1e93050a031386040c')),
}


def psi2_literal(isa, setup, at):
    """Check the literal instruction form and report its linked address."""
    if isa == 'arm64':
        adr = int.from_bytes(setup[4:8], 'little')
        require(adr & 0x9f00001f == 0x10000001, 'Psi2 scalar does not use ADR x1')
        imm = (adr >> 5 & 0x7ffff) << 2 | (adr >> 29 & 3)
        return at + 4 + instructions.signed(imm, 21), setup[:4] + setup[8:]
    if isa == 'x86_64':
        require(setup[4:7] == b'\x48\x8d\x35', 'Psi2 scalar does not use RIP-relative LEA into RSI')
        disp = int.from_bytes(setup[7:11], 'little', signed=True)
        return at + 11 + disp, setup[:4] + setup[11:]
    auipc = int.from_bytes(setup[2:6], 'little')
    addi = int.from_bytes(setup[6:10], 'little')
    require(auipc & 0xfff == 0x597 and addi & 0xfffff == 0x58593,
            'Psi2 scalar does not use AUIPC and ADDI into a1')
    return at + 2 + (instructions.signed(auipc >> 12, 20) << 12) + instructions.signed(addi >> 20, 12), (
        setup[:2] + setup[10:])

def inspect(path, os_name, isa, nm, objdump, accelerated=False):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    layout = scalar.ACCELERATED_LAYOUT if accelerated else scalar.LAYOUT
    child, _ = region(os_name, path, isa, scalar.LEAF, layout[isa][1], nm)
    code = instructions.chunks(path, entry, raw, isa, objdump)
    branches = legacy.calls(code, entry, isa)
    require(branches == [(site, child) for site in SITES[isa]], f'{path}: unexpected scalar calls')
    if isa == 'riscv64':
        require(instructions.elf_executable_bytes(path, entry + len(raw), 2) == SUFFIX,
                f'{path}: unexpected wrapper return fetch suffix')
    callers = {}
    cursor = 0
    for name, size, count in zip(CALLERS, CALLER_SIZES[isa], (1, 2, 2), strict=True):
        at, data = region(os_name, path, isa, name, size, nm)
        ops = instructions.chunks(path, at, data, isa, objdump)
        expected = SETUPS[isa][cursor:cursor + count]
        cursor += count
        require([site for site, target in legacy.calls(ops, at, isa) if target == entry] ==
                [site for site, _ in expected], f'{path}: unexpected calls from {name}')
        for site, pre in expected:
            template = bytes.fromhex(pre)
            actual = data[site-len(template):site]
            if name == CALLERS[0]:
                address, actual = psi2_literal(isa, actual, at + site - len(template))
                _, template = psi2_literal(isa, template, 0)
                require(literals.data_at(path, os_name, isa, address, len(PSI2_SCALAR)) == PSI2_SCALAR,
                        f'{path}: wrong Psi2 scalar constant')
            require(actual == template, f'{path}: wrong {name} arguments at {site:#x}')
        callers[name] = {'sites': [site for site, _ in expected], 'wrapper_delta': entry - at,
                         'caller_sha256': BINDER.sha256(data)}
    return (code, child - entry), callers


def object_provenance(obj, os_name, isa, code, nm, objdump):
    section = '__text' if os_name == 'macos' else '.text'
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    size = SIZES[isa] + (8 if isa == 'riscv64' else 0)
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[entry:entry + size]
    relocations = instructions.relocs_at(obj, entry, size, section, objdump)
    expected = []
    linked = b''.join(code)
    for i, site in reversed(tuple(enumerate(SITES[isa]))):
        if isa == 'riscv64':
            expected.extend((site + 4 * i, kind, name) for kind, name in
                            (('R_RISCV_CALL_PLT', scalar.LEAF), ('R_RISCV_RELAX', '*ABS*')))
            linked = linked[:site] + bytes.fromhex('97000000e7800000') + linked[site+4:]
        elif isa == 'arm64' and os_name == 'windows':
            expected.append((site, 'IMAGE_REL_ARM64_BRANCH26', scalar.LEAF))
            linked = linked[:site] + bytes.fromhex('00000094') + linked[site+4:]
        elif isa == 'x86_64' and os_name != 'linux' and relocations:
            kind = 'X86_64_RELOC_BRANCH' if os_name == 'macos' else 'IMAGE_REL_AMD64_REL32'
            expected.append((site+1, kind, scalar.LEAF))
            linked = linked[:site+1] + bytes(4) + linked[site+5:]
    require(sorted(relocations) == sorted(expected), f'{obj}: invalid scalar call relocations')
    require(raw == linked, f'{obj}: mismatch outside scalar call relocations')
    if isa == 'riscv64':
        require(text[entry+size:entry+size+2] == SUFFIX, f'{obj}: incorrect fetch suffix')


def verify(build, nm, objdump, lld, lld_link, ld64):
    children = scalar.check(build, nm, ROOT)
    receipts, models = {}, {}
    with TemporaryDirectory() as scratch:
        for target, child in children.items():
            accent = target.endswith('-sha')
            platform = target.removesuffix('-sha')
            os_name, isa = platform.split('-', 1)
            directory = build / platform
            member = 'bls12381x.o' if accent and isa == 'x86_64' else 'bls12381.o'
            archive = directory / ('libasm-crypto-sha.a' if accent else 'libasm-crypto.a')
            obj = directory / member
            export = ('_' if os_name == 'macos' else '') + scalar.binder.EXPORTED
            archive_bytes = archive.read_bytes()
            object_bytes = obj.read_bytes()
            index = BINDER.archive_binding(os_name, archive_bytes, object_bytes, export.encode(), member)
            probe = Path(scratch) / target
            relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
            model, callers = inspect(probe, os_name, isa, nm, objdump, accent)
            object_provenance(obj, os_name, isa, model[0], nm, objdump)
            if os_name != 'macos':
                runner = directory / ('runner' + ('-sha' if accent else '') + ('.exe' if os_name == 'windows' else ''))
                require(inspect(runner, os_name, isa, nm, objdump, accent) == (model, callers),
                        f'{target}: production runner differs from relinked probe')
            key = isa + ('-sha' if isa == 'x86_64' and accent else '')
            require(models.setdefault(key, model) == model, f'{target}: linked model differs')
            receipts[target] = {'archive_member_entry': index, 'archive_sha256': BINDER.sha256(archive_bytes),
                                'object_sha256': BINDER.sha256(object_bytes),
                                'link_sha256': BINDER.sha256(probe.read_bytes()),
                                'code_sha256': BINDER.sha256(b''.join(model[0])),
                                'call_sites': SITES[isa], 'scalar_delta': model[1],
                                'callers': callers, 'scalar_multiplication_binding': child}
    return receipts, models


def image_source(models):
    names = {'arm64': 'arm64', 'x86_64': 'x86', 'x86_64-sha': 'x86Sha', 'riscv64': 'riscv'}
    lines = ['namespace Crypto.BlsFp2MulFpStandard.Image']
    for key, name in names.items():
        code, delta = models[key]
        lines.extend(('', f'def {name}MulDelta : Int := {delta}',
                      f'def {name}Instructions : List (Array UInt8) := ['))
        lines.extend('  #[' + ', '.join(f'0x{b:02x}' for b in insn) + '],' for insn in code)
        lines.append(']')
    lines.extend(('', 'def riscvReturnFetchSuffix : Array UInt8 := #[0x01, 0x00]', '',
                  'end Crypto.BlsFp2MulFpStandard.Image', ''))
    return '\n'.join(lines)


def check(build, nm, root):
    receipts, models = verify(build, nm, 'llvm-objdump', 'ld.lld', 'lld-link', 'ld64.lld')
    require((root / MODEL).read_text() == image_source(models), 'linked bytes differ from the Lean image')
    return receipts


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    parser.add_argument('--generate', action='store_true')
    args = parser.parse_args()
    if args.generate:
        receipts, models = verify(args.build, 'llvm-nm', 'llvm-objdump', 'ld.lld', 'lld-link', 'ld64.lld')
        (ROOT / MODEL).write_text(image_source(models))
    else:
        receipts = check(args.build, 'llvm-nm', ROOT)
    print(json.dumps(receipts, indent=2, sort_keys=True))
