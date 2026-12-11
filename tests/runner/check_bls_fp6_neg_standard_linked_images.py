"""Extract and compare Fp6 negation, its leaf calls and modulus on all linked profiles."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_neg_standard_linked_images as fp2
import check_bls_fp_neg_standard_linked_images as fp
from check_arm64_artifacts import require

BINDER = fp.binder
LEAF = 'crypto_bls_fp6_neg'
FP = fp2.LEAF
MODEL = 'lean/Models/BlsFp6NegStandardImage.lean'
SIZES = {'arm64': 0x2c0, 'x86_64': 0x4f, 'riscv64': 0x5e}


def inspect(path, os_name, isa, parent_model, nm, objdump):
    entry, raw = fp2.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    instructions = fp.chunks(path, entry, raw, isa, objdump)
    if isa == 'arm64':
        pools = fp2.arm64_constants(instructions, entry)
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
        callee, code = fp2.region(os_name, path, isa, FP, fp2.SIZES[isa], nm)
        require(code == b''.join(parent_model[0]), f'{path}: Fp2 neg callee differs')
        branches = fp2.calls(instructions, entry, isa)
        require(len(branches) == 3 and all(target == callee for _, target in branches),
                f'{path}: invalid local Fp2 neg targets')
        locations = [offset for offset, _ in branches]
        delta = callee - entry
    if isa == 'riscv64':
        suffix = fp.elf_executable_bytes(path, entry + SIZES[isa], 2)
        require(suffix == bytes.fromhex('0100'), f'{path}: unexpected return fetch suffix')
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
    require(text[entry + original_size:entry + original_size + 2] == bytes.fromhex('0100'),
            f'{obj}: unexpected return fetch suffix')


def verify(build, nm, objdump, lld, lld_link, ld64, accelerated=False):
    fp_artifacts, parent_models, coefficient_models = fp2.verify(build, nm, objdump, lld, lld_link, ld64, accelerated)
    models = {}
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in (('arm64', 'x86_64') if accelerated else SIZES):
            platforms = ['linux'] if isa == 'riscv64' else ['linux', 'macos', 'windows']
            fp.artifacts.CORE_OBJECTS = tuple(
                'sha256x.o' if accelerated and name == 'sha256.o' else
                'bls12381x.o' if accelerated and isa == 'x86_64' and name == 'bls12381.o' else name
                for name in ('sha256.o', 'keccak.o', 'hmac.o', 'aes.o', 'secp256k1.o',
                             'chacha20.o', 'x25519.o', 'p256.o', 'sha512.o', 'ed25519.o', 'bls12381.o'))
            for os_name in platforms:
                target = f'{os_name}-{isa}'
                directory = build / target
                member_name = 'bls12381x.o' if accelerated and isa == 'x86_64' else fp.MEMBER
                obj = directory / member_name
                archive = directory / ('libasm-crypto-sha.a' if accelerated else 'libasm-crypto.a')
                bytes_ = archive.read_bytes()
                export = ('_' if os_name == 'macos' else '') + fp.EXPORTED
                member = obj.read_bytes()
                require(BINDER.archive_object(bytes_, member_name) == member, f'{target}: archive member differs')
                index = BINDER.archive_binding(os_name, bytes_, member, export.encode(), member_name)
                probe = Path(scratch) / target
                fp2.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                linked = inspect(probe, os_name, isa, parent_models[isa], nm, objdump)
                require(models.setdefault(isa, linked) == linked, f'{target}: native images differ')
                object_provenance(obj, os_name, isa, linked[0], linked[1], nm, objdump)
                runner_digest = {}
                if os_name != 'macos':
                    entrypoint = 'runner-sha' if accelerated else 'runner'
                    runner = directory / (entrypoint + ('.exe' if os_name == 'windows' else ''))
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
                    **({'return_fetch_suffix': '0100'} if isa == 'riscv64' else {}),
                    **({'fp2_neg': fp_artifacts[target]} if isa != 'arm64' else {}),
                    **runner_digest,
                }
    return report, models, parent_models, coefficient_models


def image_source(models):
    lines = ['namespace Crypto.BlsFp6NegStandard']
    for isa, name in [('arm64', 'arm64'), ('x86_64', 'x86'), ('riscv64', 'riscv')]:
        instructions, sites, delta = models[isa]
        lines += ['', f'def {name}ReferenceDelta : Int := {delta}',
                  f'def {name}ReferenceSites : List Nat := {sites}',
                  f'def {name}Instructions : List (Array UInt8) := [']
        for index, instruction in enumerate(instructions):
            line = '  #[' + ', '.join(f'0x{byte:02x}' for byte in instruction) + ']'
            lines.append(line + (',' if index + 1 < len(instructions) else ''))
        lines.append(']')
    lines += ['', 'end Crypto.BlsFp6NegStandard', '']
    return '\n'.join(lines)


def check(build, nm, root, *, objdump='llvm-objdump', lld='ld.lld', lld_link='lld-link',
          ld64='ld64.lld', accelerated=False):
    from generate_riscv64_sail_decode import instruction_chunks

    report, models, _, _ = verify(build, nm, objdump, lld, lld_link, ld64, accelerated)
    fp2.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64,
              accelerated=accelerated)
    model = root / MODEL
    source = model.read_text()
    names = {'arm64': 'arm64', 'x86_64': 'x86', 'riscv64': 'riscv'}
    for isa, (code, sites, delta) in models.items():
        name = names[isa]
        checked = instruction_chunks('BlsFp6NegStandard', f'{name}Instructions',
                                     has_namespace=False, model_dir=model.parent)
        require(tuple(code) == checked, f'{isa}: Fp6 negation bytes differ from the model')
        require(f'def {name}ReferenceDelta : Int := {delta}\n' in source,
                f'{isa}: reference target delta differs')
        require(f'def {name}ReferenceSites : List Nat := {sites}\n' in source,
                f'{isa}: reference offsets differ')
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
