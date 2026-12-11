"""Extract and compare Fp2 negation, its leaf calls and modulus on all linked profiles."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_neg_standard_linked_images as add
from check_arm64_artifacts import require

BINDER = add.binder
LEAF = 'crypto_bls_fp2_neg'
FP = 'crypto_bls_fp_neg'
MODEL = 'lean/Models/BlsFp2NegStandardImage.lean'
SIZES = {'arm64': 0xf0, 'x86_64': 0x3c, 'riscv64': 0x52}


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
                locations.append((address - entry, address + add.signed(displacement, 21)))
        address += len(instruction)
    return locations


def arm64_constants(code, base):
    pointers = []
    for index, instruction in enumerate(code):
        word = int.from_bytes(instruction, 'little')
        if word & 0x9f00001f == 0x10000010:
            displacement = add.signed(((word >> 5) & 0x7ffff) * 4 + ((word >> 29) & 3), 21)
            pointers.append((index * 4, base + index * 4 + displacement))
    return pointers


def region(os_name, path, isa, name, size, nm):
    if os_name == 'linux':
        return BINDER.loaded_code(path, add.LAYOUT[isa][0], size, nm, leaf=name)
    if os_name == 'macos':
        return BINDER.macho_code(path, isa, size, nm, leaf=name)
    return BINDER.pe_code(path, isa, size, nm, leaf=name)


def relink(isa, os_name, archive, probe, export, lld, lld_link, ld64):
    if os_name == 'linux':
        args = [lld, f'--entry={export}', '-Ttext=0x220000', '-o', probe, archive]
    elif os_name == 'macos':
        args = [ld64, '-arch', isa, '-platform_version', 'macos', '12.0', '12.0',
                '-no_uuid', '-e', export, '-u', export, '-o', probe, archive]
    else:
        cpu = {'arm64': 'arm64', 'x86_64': 'x64'}[isa]
        args = [lld_link, f'/machine:{cpu}', f'/entry:{export}', '/subsystem:console',
                '/nodefaultlib', '/timestamp:0', '/debug:dwarf', f'/out:{probe}', archive]
    subprocess.run(args, check=True)


def inspect(path, os_name, isa, parent_model, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    instructions = add.chunks(path, entry, raw, isa, objdump)
    if isa == 'arm64':
        pools = arm64_constants(instructions, entry)
        require(len(pools) == 2 and pools[0][1] == pools[1][1], f'{path}: expected two references to one modulus')
        for _, address in pools:
            if os_name == 'linux':
                add.elf_constant(path, address)
            else:
                reader = BINDER.macho_code_at if os_name == 'macos' else BINDER.pe_code_at
                add.section_constant(reader, path, isa, address)
        locations = [offset for offset, _ in pools]
        delta = pools[0][1] - entry
    else:
        callee, code = region(os_name, path, isa, FP, add.LAYOUT[isa][1], nm)
        require(code == b''.join(parent_model[0]), f'{path}: Fp neg callee differs')
        branches = calls(instructions, entry, isa)
        require(len(branches) == 2 and all(target == callee for _, target in branches),
                f'{path}: invalid local Fp neg targets')
        locations = [offset for offset, _ in branches]
        delta = callee - entry
    if isa == 'riscv64':
        add.elf_executable_bytes(path, entry + SIZES[isa], 2)
    return instructions, locations, delta


def object_provenance(obj, os_name, isa, code, sites, nm, objdump):
    section = '__text' if os_name == 'macos' else '.text'
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    original_size = SIZES[isa] + (8 if isa == 'riscv64' else 0)
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[entry:entry + original_size]
    require(len(raw) == original_size, f'{obj}: short local entry')
    relocations = add.relocs_at(obj, entry, original_size, section, objdump)
    if isa == 'x86_64' and os_name in ('macos', 'windows'):
        kind = 'X86_64_RELOC_BRANCH' if os_name == 'macos' else 'IMAGE_REL_AMD64_REL32'
        require(sorted(relocations) == [(site + 1, kind, FP) for site in sites],
                f'{obj}: expected two direct branch relocations to Fp negation')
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
    original_sites = [36, 52]
    expected = [
        (offset, kind, target)
        for offset in original_sites
        for kind, target in [('R_RISCV_CALL_PLT', FP), ('R_RISCV_RELAX', '*ABS*')]
    ]
    require(relocations == expected, f'{obj}: expected two relaxable calls to Fp negation')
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


def verify(build, nm, objdump, lld, lld_link, ld64, accelerated=False):
    fp_artifacts, parent_models = add.verify(build, nm, objdump, lld, lld_link, ld64, accelerated)
    models = {}
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in (('arm64', 'x86_64') if accelerated else SIZES):
            platforms = ['linux'] if isa == 'riscv64' else ['linux', 'macos', 'windows']
            add.artifacts.CORE_OBJECTS = tuple(
                'sha256x.o' if accelerated and name == 'sha256.o' else
                'bls12381x.o' if accelerated and isa == 'x86_64' and name == 'bls12381.o' else name
                for name in ('sha256.o', 'keccak.o', 'hmac.o', 'aes.o', 'secp256k1.o',
                             'chacha20.o', 'x25519.o', 'p256.o', 'sha512.o', 'ed25519.o', 'bls12381.o'))
            for os_name in platforms:
                target = f'{os_name}-{isa}'
                directory = build / target
                member_name = 'bls12381x.o' if accelerated and isa == 'x86_64' else add.MEMBER
                obj = directory / member_name
                archive = directory / ('libasm-crypto-sha.a' if accelerated else 'libasm-crypto.a')
                bytes_ = archive.read_bytes()
                export = ('_' if os_name == 'macos' else '') + add.EXPORTED
                member = obj.read_bytes()
                require(BINDER.archive_object(bytes_, member_name) == member, f'{target}: archive member differs')
                index = BINDER.archive_binding(os_name, bytes_, member, export.encode(), member_name)
                probe = Path(scratch) / target
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                linked = inspect(probe, os_name, isa, parent_models[isa], nm, objdump)
                require(models.setdefault(isa, linked) == linked, f'{target}: native images differ')
                object_provenance(obj, os_name, isa, linked[0], linked[1], nm, objdump)
                runner_digest = {}
                if os_name != 'macos':
                    runner = directory / ((('runner-sha' if accelerated else 'runner') + '.exe') if os_name == 'windows' else ('runner-sha' if accelerated else 'runner'))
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
                    'fp_neg': fp_artifacts[target],
                    **runner_digest,
                }
    return report, models, parent_models


def image_source(models):
    lines = ['namespace Crypto.BlsFp2NegStandard']
    for isa, name in [('arm64', 'arm64'), ('x86_64', 'x86'), ('riscv64', 'riscv')]:
        instructions, sites, delta = models[isa]
        lines += ['', f'def {name}ReferenceDelta : Int := {delta}',
                  f'def {name}ReferenceSites : List Nat := {sites}',
                  f'def {name}Instructions : List (Array UInt8) := [']
        for index, instruction in enumerate(instructions):
            line = '  #[' + ', '.join(f'0x{byte:02x}' for byte in instruction) + ']'
            lines.append(line + (',' if index + 1 < len(instructions) else ''))
        lines.append(']')
    lines += ['', 'end Crypto.BlsFp2NegStandard', '']
    return '\n'.join(lines)


def check(build, nm, root, *, objdump='llvm-objdump', lld='ld.lld', lld_link='lld-link', ld64='ld64.lld',
          accelerated=False):
    from generate_riscv64_sail_decode import instruction_chunks

    report, models, parents = verify(build, nm, objdump, lld, lld_link, ld64, accelerated)
    model_dir = (root / MODEL).parent
    source = (root / MODEL).read_text()
    names = {'arm64': 'arm64', 'x86_64': 'x86', 'riscv64': 'riscv'}
    for isa, (bytecode, sites, delta) in models.items():
        name = names[isa]
        require(tuple(bytecode) == instruction_chunks("BlsFp2NegStandard", f"{name}Instructions", has_namespace=False, model_dir=model_dir),
                f"{isa}: wrapper bytes differ from the checked model")
        require(f"def {name}ReferenceDelta : Int := {delta}\n" in source,
                f"{isa}: wrapper target delta differs")
        require(f"def {name}ReferenceSites : List Nat := {sites}\n" in source,
                f"{isa}: wrapper target offsets differ")
    for isa, (bytecode, _) in parents.items():
        if isa == 'arm64':
            continue
        name = names[isa]
        require(tuple(bytecode) == instruction_chunks("BlsFpNegStandard", f"{name}Instructions", has_namespace=False, model_dir=model_dir),
                f"{isa}: callee bytes differ from the checked model")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    parser.add_argument('--nm', default='llvm-nm')
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--lld', default='ld.lld')
    parser.add_argument('--lld-link', default='lld-link')
    parser.add_argument('--ld64', default='ld64.lld')
    parser.add_argument('--accelerated', action='store_true')
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, ROOT, objdump=args.objdump,
                           lld=args.lld, lld_link=args.lld_link, ld64=args.ld64, accelerated=args.accelerated), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
