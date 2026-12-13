"""Extract and compare Fp6 negation, its leaf calls and modulus on the seven linked targets."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_neg_linked_images as fp2
import check_bls_fp_neg_linked_images as fp
from check_arm64_artifacts import require

BINDER = fp.binder
LEAF = 'crypto_bls_fp12_conjugate_upper'
FP = 'crypto_bls_fp2_neg_legacy'
MODEL = 'lean/Models/BlsFp6NegImage.lean'
SIZES = {'arm64': 0x2bc, 'x86_64': 0x4f, 'riscv64': 0x5e}


def calls(code, entry, isa):
    address = entry
    locations = []
    for instruction in code:
        if isa == 'x86_64' and len(instruction) == 5 and instruction[0] == 0xe8:
            displacement = int.from_bytes(instruction[1:], 'little', signed=True)
            locations.append((address - entry, address + 5 + displacement))
        elif isa == 'riscv64' and len(instruction) == 4:
            word = int.from_bytes(instruction, 'little')
            if word & 0xfff == 0xef:
                displacement = ((word >> 31) << 20) | ((word & 0xff000)) | (((word >> 20) & 1) << 11) | (((word >> 21) & 0x3ff) << 1)
                locations.append((address - entry, address + fp.signed(displacement, 21)))
        address += len(instruction)
    return locations


def arm64_constants(code, base):
    pointers = []
    for index, instruction in enumerate(code):
        word = int.from_bytes(instruction, 'little')
        if word & 0x9f00001f == 0x10000010:
            displacement = fp.signed(((word >> 5) & 0x7ffff) * 4 + ((word >> 29) & 3), 21)
            pointers.append((index * 4, base + index * 4 + displacement))
    return pointers


def region(os_name, path, isa, name, size, nm):
    if os_name == 'linux':
        return BINDER.loaded_code(path, fp.LAYOUT[isa][0], size, nm, leaf=name)
    if os_name == 'macos':
        return BINDER.macho_code(path, isa, size, nm, leaf=name)
    return BINDER.pe_code(path, isa, size, nm, leaf=name)


def relink(isa, os_name, archive, probe, export, lld, lld_link, ld64, *, cwd=None):
    if os_name == 'linux':
        args = [lld, f'--entry={export}', '-Ttext=0x220000', '-o', probe, archive]
    elif os_name == 'macos':
        args = [ld64, '-arch', isa, '-platform_version', 'macos', '12.0', '12.0',
                '-no_uuid', '-e', export, '-u', export, '-o', probe, archive]
    else:
        cpu = {'arm64': 'arm64', 'x86_64': 'x64'}[isa]
        args = [lld_link, f'/machine:{cpu}', f'/entry:{export}', '/subsystem:console',
                '/nodefaultlib', '/timestamp:0', '/debug:dwarf', f'/out:{probe}', archive]
    subprocess.run(args, check=True, cwd=cwd)


def inspect(path, os_name, isa, parent_model, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    instructions = fp.chunks(path, entry, raw, isa, objdump)
    if isa == 'arm64':
        pools = arm64_constants(instructions, entry)
        require(len(pools) == 6 and all(address == pools[0][1] for _, address in pools), f'{path}: expected six references to one modulus')
        for _, address in pools:
            if os_name == 'linux':
                fp.elf_constant(path, address)
            else:
                reader = BINDER.macho_code_at if os_name == 'macos' else BINDER.pe_code_at
                fp.section_constant(reader, path, isa, address)
        locations = [offset for offset, _ in pools]
        delta = pools[0][1] - entry
    else:
        callee, code = region(os_name, path, isa, FP, fp2.SIZES[isa], nm)
        require(code == b''.join(parent_model[0]), f'{path}: Fp2 neg callee differs')
        branches = calls(instructions, entry, isa)
        require(len(branches) == 3 and all(target == callee for _, target in branches),
                f'{path}: invalid local Fp2 neg targets')
        locations = [offset for offset, _ in branches]
        delta = callee - entry
    if isa == 'riscv64':
        fp.elf_executable_bytes(path, entry + SIZES[isa], 2)
    return instructions, locations, delta


def object_provenance(obj, os_name, isa, code, sites, nm, objdump):
    section = '__text' if os_name == 'macos' else '.text'
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    original_size = SIZES[isa] + (12 if isa == 'riscv64' else 0)
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[entry:entry + original_size]
    require(len(raw) == original_size, f'{obj}: short local entry')
    relocations = fp.relocs_at(obj, entry, original_size, section, objdump)
    if isa == 'x86_64' and os_name in ('macos', 'windows'):
        kind = 'X86_64_RELOC_BRANCH' if os_name == 'macos' else 'IMAGE_REL_AMD64_REL32'
        require(sorted(relocations) == [(site + 1, kind, FP) for site in sites],
                f'{obj}: expected three direct branch relocations to Fp2 negation')
        linked = b''.join(code)
        for site in sites:
            require(raw[site:site + 5] == b'\xe8' + bytes(4), f'{obj}: invalid branch encoding or addend')
            linked = linked[:site + 1] + bytes(4) + linked[site + 5:]
        require(raw == linked, f'{obj}: object differs outside the pinned branch relocations')
        return
    if isa != 'riscv64':
        require(not relocations, f'{obj}: unexpected relocation within the local entry')
        require(raw == b''.join(code), f'{obj}: object bytes differ from the linked routine')
        return
    original_sites = [36, 52, 68]
    expected = [
        (offset, kind, target)
        for offset in original_sites
        for kind, target in [('R_RISCV_CALL_PLT', FP), ('R_RISCV_RELAX', '*ABS*')]
    ]
    require(relocations == expected, f'{obj}: expected three relaxable calls to Fp2 negation')
    linked = b''.join(code)
    object_cursor = linked_cursor = 0
    for source, target in zip(original_sites, sites):
        require(raw[source:source + 8] == bytes.fromhex('97000000e7800000'),
                f'{obj}: invalid pre-relaxation AUIPC/JALR call pair')
        require(raw[object_cursor:source] == linked[linked_cursor:target],
                f'{obj}: linked code changed outside a validated local call')
        object_cursor, linked_cursor = source + 8, target + 4
    require(raw[object_cursor:] == linked[linked_cursor:],
            f'{obj}: linked epilogue differs from the object')


def verify(build, nm, objdump, lld, lld_link, ld64):
    fp_artifacts, parent_models, coefficient_models = fp2.verify(build, nm, objdump, lld, lld_link, ld64)
    models = {}
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in SIZES:
            platforms = ['linux'] if isa == 'riscv64' else ['linux', 'macos', 'windows']
            for os_name in platforms:
                target = f'{os_name}-{isa}'
                directory = build / target
                obj, archive = directory / fp.MEMBER, directory / 'libasm-crypto.a'
                bytes_ = archive.read_bytes()
                export = ('_' if os_name == 'macos' else '') + fp.EXPORTED
                member = obj.read_bytes()
                require(BINDER.archive_object(bytes_, fp.MEMBER) == member, f'{target}: archive member differs')
                index = BINDER.archive_binding(os_name, bytes_, member, export.encode(), fp.MEMBER)
                probe = Path(scratch) / target
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                linked = inspect(probe, os_name, isa, parent_models[isa], nm, objdump)
                require(models.setdefault(isa, linked) == linked, f'{target}: native images differ')
                object_provenance(obj, os_name, isa, linked[0], linked[1], nm, objdump)
                runner_digest = {}
                if os_name != 'macos':
                    runner = directory / ('runner.exe' if os_name == 'windows' else 'runner')
                    require(inspect(runner, os_name, isa, parent_models[isa], nm, objdump) == linked,
                            f'{target}: runner differs')
                    runner_digest = {'runner_sha256': BINDER.sha256(runner.read_bytes())}
                report[target] = {
                    'archive_member_entry': index,
                    'archive_sha256': BINDER.sha256(bytes_),
                    'object_sha256': BINDER.sha256(member),
                    'relink_sha256': BINDER.sha256(probe.read_bytes()),
                    'code_sha256': BINDER.sha256(b''.join(linked[0])),
                    'reference_offsets': linked[1],
                    'reference_delta': linked[2],
                    'fp2_neg': fp_artifacts[target],
                    **runner_digest,
                }
    return report, models, parent_models, coefficient_models


def image_source(models):
    lines = ['namespace Crypto.BlsFp6Neg']
    for isa, name in [('arm64', 'arm64'), ('x86_64', 'x86'), ('riscv64', 'riscv')]:
        instructions, sites, delta = models[isa]
        lines += ['', f'def {name}ReferenceDelta : Int := {delta}',
                  f'def {name}ReferenceSites : List Nat := {sites}',
                  f'def {name}Instructions : List (Array UInt8) := [']
        for index, instruction in enumerate(instructions):
            line = '  #[' + ', '.join(f'0x{byte:02x}' for byte in instruction) + ']'
            lines.append(line + (',' if index + 1 < len(instructions) else ''))
        lines.append(']')
    lines += ['', 'end Crypto.BlsFp6Neg', '']
    return '\n'.join(lines)


def check(build, nm, root, *, objdump='llvm-objdump', lld='ld.lld', lld_link='lld-link', ld64='ld64.lld'):
    report, models, parents, coefficients = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / MODEL).read_text() == image_source(models),
            'BLS Fp6 negation model differs from rebuilt linked artifact')
    require((root / fp2.MODEL).read_text() == fp2.image_source(parents),
            'BLS Fp2 call target differs from the checked Fp2 negation model')
    require((root / fp.IMAGE).read_text() == fp.image_source(coefficients),
            'BLS Fp call target differs from the checked Fp negation model')
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    parser.add_argument('--nm', default='llvm-nm')
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--lld', default='ld.lld')
    parser.add_argument('--lld-link', default='lld-link')
    parser.add_argument('--ld64', default='ld64.lld')
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, ROOT, objdump=args.objdump,
                           lld=args.lld, lld_link=args.lld_link, ld64=args.ld64), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
