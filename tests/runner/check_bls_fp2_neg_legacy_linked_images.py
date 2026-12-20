"""Extract and compare output-first Fp2 negation, its leaf calls and modulus on all linked profiles."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_neg_standard_linked_images as add
from check_arm64_artifacts import require

BINDER = add.binder
LEAF = 'crypto_bls_fp2_neg_legacy'
FP = 'crypto_bls_fp_neg'
MODEL = 'lean/Models/BlsFp2NegLegacyImage.lean'
SIZES = {'arm64': 0xec, 'x86_64': 0xf4, 'riscv64': 0x82}


from check_bls_fp2_neg_standard_linked_images import calls, arm64_constants, region, relink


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
    original_sites = [60, 100]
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
                ('sha256x.o' if accelerated else 'sha256.o') if name in ('sha256.o', 'sha256x.o') else
                ('bls12381x.o' if accelerated and isa == 'x86_64' else 'bls12381.o')
                if name in ('bls12381.o', 'bls12381x.o') else name
                for name in add.artifacts.CORE_OBJECTS)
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
    lines = ['namespace Crypto.BlsFp2NegLegacy']
    for isa, name in [('arm64', 'arm64'), ('x86_64', 'x86'), ('x86_64-sha', 'x86Sha'), ('riscv64', 'riscv')]:
        instructions, sites, delta = models[isa]
        lines += ['', f'def {name}ReferenceDelta : Int := {delta}',
                  f'def {name}ReferenceSites : List Nat := {sites}',
                  f'def {name}Instructions : List (Array UInt8) := [']
        for index, instruction in enumerate(instructions):
            line = '  #[' + ', '.join(f'0x{byte:02x}' for byte in instruction) + ']'
            lines.append(line + (',' if index + 1 < len(instructions) else ''))
        lines.append(']')
    lines += ['', 'end Crypto.BlsFp2NegLegacy', '']
    return '\n'.join(lines)



def extract(build, nm='llvm-nm', objdump='llvm-objdump', lld='ld.lld', lld_link='lld-link', ld64='ld64.lld'):
    tools = (nm, objdump, lld, lld_link, ld64)
    members = add.artifacts.CORE_OBJECTS
    try:
        reports, models, parents = verify(build, *tools)
        extra, accelerated, children = verify(build, *tools, accelerated=True)
    finally:
        add.artifacts.CORE_OBJECTS = members
    require(models['arm64'] == accelerated['arm64'], 'ARM64 legacy images differ')
    for isa in accelerated:
        require(parents[isa] == children[isa], f'{isa}: scalar binding differs')
    models['x86_64-sha'] = accelerated['x86_64']
    reports.update({target + '-sha': report for target, report in extra.items()})
    require(len(reports) == 13, 'incomplete legacy negation profiles')
    return reports, models, parents


def check(build, nm, root, **tools):
    reports, models, parents = extract(build, nm, **tools)
    require((root / MODEL).read_text() == image_source(models), 'legacy Fp2 negation image differs')
    require((root / add.IMAGE).read_text() == add.image_source(parents), 'scalar negation image differs')
    return reports


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-model', action='store_true')
    if parser.parse_args().write_model:
        _, models, _ = extract(ROOT / 'build')
        (ROOT / MODEL).write_text(image_source(models))
    else:
        print(json.dumps(check(ROOT / 'build', 'llvm-nm', ROOT), indent=2, sort_keys=True))
