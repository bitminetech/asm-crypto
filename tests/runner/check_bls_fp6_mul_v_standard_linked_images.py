#!/usr/bin/env python3
"""Bind Fp6 multiplication by v, the Fp2 multiplier, and all production calls."""
import argparse
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_fp2_mul_nr_standard_linked_images as fp2
import check_bls_fp6_sub_standard_linked_images as fp6_sub
from check_arm64_artifacts import require

ROOT = fp2.ROOT
LEAF = 'crypto_bls_fp6_mul_v'
MODEL = 'lean/Models/BlsFp6MulVStandardImage.lean'
SIZE = {'arm64': 252, 'x86_64': 581, 'riscv64': 150}
SITE = {'arm64': 48, 'x86_64': 31, 'riscv64': 38}
SUFFIX = bytes.fromhex('1300')
CHILD_ARGUMENTS = {
    'arm64': '80020391e1030091',
    'x86_64': '488dbdc0000000488d3424',
    'riscv64': '1305090c8a85',
}
CALLERS = fp6_sub.CALLERS
CALLER_ARGUMENTS = {
    'arm64': (
        ((0xa4, 'e0830491e1830d91'),),
        ((0x50, '60820491e1830491'),),
        ((0x50, '8082049161020091'),
         (0x8c, 'e003009161820491')),
        (),  # The sparse line product calls Fp2 directly.
    ),
    'x86_64': (
        ((0xd0, '488dbc2420010000488db42460030000'),),
        ((0x50, '488dbb20010000488db42420010000'),),
        ((0x4d, '488dbd20010000488d33'),
         (0x9b, '488d3c24488db320010000')),
        (),  # The sparse line product calls Fp2 directly.
    ),
    'riscv64': (
        ((0x8e, '08128c16'),),
        ((0x54, '0a850c12'),),
        ((0x56, '13050912a685'),
         (0x82, '0a8593850412')),
        (),  # The sparse line product calls Fp2 directly.
    ),
}


def parsed(path, os_name, isa, symbol, size, nm, objdump):
    base, raw = fp2.region(os_name, path, isa, symbol, size, nm)
    code = fp2.scalar.chunks(path, base, raw, isa, objdump)
    offset = 0
    calls = {}
    for insn in code:
        target = fp2.call_target(insn, base + offset, isa)
        if target is not None:
            calls[offset] = target
        offset += len(insn)
    return base, raw, code, calls


def check_arguments(path, raw, site, arguments):
    encoded = bytes.fromhex(arguments)
    require(raw[site - len(encoded):site] == encoded, f'{path}: argument bytes differ at {site:#x}')


def inspect(path, os_name, isa, nm, objdump):
    base, raw, code, calls = parsed(path, os_name, isa, LEAF, SIZE[isa], nm, objdump)
    target, _ = fp2.region(os_name, path, isa, fp2.LEAF, fp2.SIZE[isa], nm)
    site = SITE[isa]
    require(calls == {site: target}, f'{path}: expected exactly one call to the standard Fp2 wrapper')
    check_arguments(path, raw, site, CHILD_ARGUMENTS[isa])
    if isa == 'riscv64':
        require(fp2.scalar.elf_executable_bytes(path, base + len(raw), 2) == SUFFIX,
                f'{path}: unexpected Fp6 return-fetch suffix')
    receipts = {}
    for symbol, size, expected in zip(CALLERS, fp6_sub.CALLER_SIZES[isa], CALLER_ARGUMENTS[isa], strict=True):
        caller, caller_raw, _, branches = parsed(path, os_name, isa, symbol, size, nm, objdump)
        sites = [at for at, dest in branches.items() if dest == base]
        require(sites == [at for at, _ in expected], f'{path}: unexpected Fp6 calls from {symbol}')
        for at, arguments in expected:
            check_arguments(path, caller_raw, at, arguments)
        receipts[symbol] = {
            'sites': sites,
            'target_delta': base - caller,
            'code_sha256': fp2.scalar.binder.sha256(caller_raw),
        }
    return (code, target - base), receipts


def object_provenance(obj, os_name, isa, code, nm, objdump):
    binder = fp2.scalar.binder
    section = '__text' if os_name == 'macos' else '.text'
    entry, _ = binder.symbol(obj, nm, leaf=LEAF)
    text = bytes(binder.object_text(objdump, obj, section))
    size = SIZE[isa] + (4 if isa == 'riscv64' else 0)
    raw = text[entry:entry + size]
    site = SITE[isa]
    linked = b''.join(code)
    relocations = fp2.scalar.relocs_at(obj, entry, size, section, objdump)
    if isa == 'riscv64':
        expected = [(site, 'R_RISCV_CALL_PLT', fp2.LEAF), (site, 'R_RISCV_RELAX', '*ABS*')]
        require(relocations == expected, f'{obj}: unexpected Fp2 call relocation')
        linked = linked[:site] + bytes.fromhex('97000000e7800000') + linked[site + 4:]
        alignment = fp2.scalar.relocs_at(obj, entry + size, 14, section, objdump)
        require(alignment == [(0, 'R_RISCV_ALIGN', '*ABS*+0xe')],
                f'{obj}: missing return-fetch alignment relocation')
        require(text[entry + size:entry + size + 14] == bytes.fromhex('0100' + '13000000' * 3),
                f'{obj}: unexpected return-fetch alignment padding')
    elif isa == 'arm64' and os_name == 'windows':
        require(relocations == [(site, 'IMAGE_REL_ARM64_BRANCH26', fp2.LEAF)],
                f'{obj}: unexpected Fp2 call relocation')
        linked = linked[:site] + bytes.fromhex('00000094') + linked[site + 4:]
    elif isa == 'x86_64' and os_name != 'linux' and relocations:
        kind = 'X86_64_RELOC_BRANCH' if os_name == 'macos' else 'IMAGE_REL_AMD64_REL32'
        require(relocations == [(site + 1, kind, fp2.LEAF)], f'{obj}: unexpected Fp2 call relocation')
        linked = linked[:site + 1] + bytes(4) + linked[site + 5:]
    else:
        require(not relocations, f'{obj}: unexpected wrapper relocations')
    require(raw == linked, f'{obj}: object bytes differ from linked wrapper')


def verify(build, nm, objdump, lld, lld_link, ld64, root):
    binder = fp2.scalar.binder
    children = fp2.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    outputs = {}
    models = {}
    with TemporaryDirectory() as scratch:
        for name, receipt in children.items():
            sha = name.endswith('-sha')
            target = name.removesuffix('-sha')
            os_name, isa = target.split('-', 1)
            member = 'bls12381x.o' if sha and isa == 'x86_64' else 'bls12381.o'
            obj = build / target / member
            archive = build / target / ('libasm-crypto-sha.a' if sha else 'libasm-crypto.a')
            export = ('_' if os_name == 'macos' else '') + fp2.scalar.EXPORTED
            probe = Path(scratch) / name
            fp2.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
            model, callers = inspect(probe, os_name, isa, nm, objdump)
            object_provenance(obj, os_name, isa, model[0], nm, objdump)
            key = isa + ('-sha' if sha and isa == 'x86_64' else '')
            require(models.setdefault(key, model) == model, f'{name}: linked Fp6 model differs')
            if os_name != 'macos':
                runner = 'runner' + ('-sha' if sha else '') + ('.exe' if os_name == 'windows' else '')
                require(inspect(build / target / runner, os_name, isa, nm, objdump) == (model, callers),
                        f'{name}: runner differs from the relinked probe')
            outputs[name] = {
                'fp2_binding': receipt,
                'callers': callers,
                'call_site': SITE[isa],
                'fp2_delta': model[1],
                'wrapper_sha256': binder.sha256(b''.join(model[0])),
                'link_sha256': binder.sha256(probe.read_bytes()),
                **({'wrapper_return_fetch_suffix': SUFFIX.hex()} if isa == 'riscv64' else {}),
            }
    return outputs, models


def image_source(models):
    lines = ['namespace Crypto.BlsFp6MulVStandard.Image']
    names = {'arm64': 'arm64', 'x86_64': 'x86', 'x86_64-sha': 'x86Sha', 'riscv64': 'riscv'}
    for key, name in names.items():
        code, delta = models[key]
        isa = key.removesuffix('-sha')
        lines += ['', f'def {name}CallOffset : Nat := {SITE[isa]}',
                  f'def {name}CalleeDelta : Int := {delta}',
                  f'def {name}Instructions : List (Array UInt8) := [']
        for insn in code:
            lines.append('  #[' + ', '.join(f'0x{byte:02x}' for byte in insn) + '],')
        lines.append(']')
    lines += ['', 'def riscvReturnFetchSuffix : Array UInt8 := #[0x13, 0x00]', '',
              'end Crypto.BlsFp6MulVStandard.Image', '']
    return '\n'.join(lines)


def check(build, nm, root, *, objdump='llvm-objdump', lld='ld.lld', lld_link='lld-link', ld64='ld64.lld'):
    report, models = verify(build, nm, objdump, lld, lld_link, ld64, root)
    require((root / MODEL).read_text(encoding='utf-8') == image_source(models), 'Fp6 rotation model differs')
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit-lean', action='store_true')
    args = parser.parse_args()
    if args.emit_lean:
        _, extracted = verify(ROOT / 'build', 'llvm-nm', 'llvm-objdump', 'ld.lld', 'lld-link', 'ld64.lld', ROOT)
        print(image_source(extracted), end='')
    else:
        print(json.dumps(check(ROOT / 'build', 'llvm-nm', ROOT), indent=2, sort_keys=True))
