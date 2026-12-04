"""Bind the Fp12 conjugation entry and its Fp6 negation call on seven targets."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp6_neg_linked_images as fp6
from check_arm64_artifacts import require

FP = fp6.fp
BINDER = fp6.BINDER
LEAF = 'crypto_bls_fp12_conjugate'
CALLEE = 'crypto_bls_fp6_neg'
MODEL = 'lean/Models/BlsFp12ConjugateImage.lean'
SIZES = {'arm64': 0xe4, 'x86_64': 0x235, 'riscv64': 0x64}


def arm64_calls(code, entry):
    targets = []
    for i, instruction in enumerate(code):
        word = int.from_bytes(instruction, 'little')
        if word >> 26 == 0x25:
            site = 4 * i
            targets.append((site, entry + site + 4 * FP.signed(word & 0x3ffffff, 26)))
    return targets


def inspect(path, os_name, isa, parent, nm, objdump):
    entry, raw = fp6.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = FP.chunks(path, entry, raw, isa, objdump)
    target, child = fp6.region(os_name, path, isa, CALLEE, fp6.SIZES[isa], nm)
    require(child == b''.join(parent[0]), f'{path}: Fp6 negation differs from its checked image')
    calls = arm64_calls(code, entry) if isa == 'arm64' else fp6.calls(code, entry, isa)
    require(len(calls) == 1 and calls[0][1] == target, f'{path}: invalid Fp6 negation call target')
    if isa == 'riscv64':
        FP.elf_executable_bytes(path, entry + SIZES[isa], 2)
    return code, [calls[0][0]], target - entry


def object_provenance(obj, os_name, isa, code, site, nm, objdump):
    section = '__text' if os_name == 'macos' else '.text'
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    original_size = SIZES[isa] + (4 if isa == 'riscv64' else 0)
    data = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + original_size]
    require(len(data) == original_size, f'{obj}: short local entry')
    relocations = FP.relocs_at(obj, entry, original_size, section, objdump)
    linked = b''.join(code)
    if isa == 'arm64' and os_name == 'windows':
        require(relocations == [(site, 'IMAGE_REL_ARM64_BRANCH26', CALLEE)],
                f'{obj}: wrong ARM64 branch relocation')
        expected = linked[:site] + bytes.fromhex('00000094') + linked[site + 4:]
    elif isa == 'x86_64' and os_name in ('macos', 'windows'):
        kind = 'X86_64_RELOC_BRANCH' if os_name == 'macos' else 'IMAGE_REL_AMD64_REL32'
        require(relocations == [(site + 1, kind, CALLEE)], f'{obj}: wrong x86-64 branch relocation')
        expected = linked[:site + 1] + bytes(4) + linked[site + 5:]
    elif isa == 'riscv64':
        require(sorted(relocations) == [(site, 'R_RISCV_CALL_PLT', CALLEE), (site, 'R_RISCV_RELAX', '*ABS*')],
                f'{obj}: wrong RV64 relaxed call relocations')
        expected = linked[:site] + bytes.fromhex('97000000e7800000') + linked[site + 4:]
    else:
        require(not relocations, f'{obj}: unexpected relocation within the local entry')
        expected = linked
    require(data == expected, f'{obj}: object differs outside the validated call relocation')


def image_source(models):
    return fp6.image_source(models).replace('BlsFp6Neg', 'BlsFp12Conjugate')


def verify(build, nm, objdump, lld, lld_link, ld64):
    fp6_artifacts, parents, quadratics, coefficients = fp6.verify(build, nm, objdump, lld, lld_link, ld64)
    models = {}
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in SIZES:
            platforms = ['linux'] if isa == 'riscv64' else ['linux', 'macos', 'windows']
            for os_name in platforms:
                target = f'{os_name}-{isa}'
                directory = build / target
                obj = directory / FP.MEMBER
                archive = directory / 'libasm-crypto.a'
                archive_bytes, member = archive.read_bytes(), obj.read_bytes()
                export = ('_' if os_name == 'macos' else '') + FP.EXPORTED
                require(BINDER.archive_object(archive_bytes, FP.MEMBER) == member,
                        f'{target}: archive member differs')
                index = BINDER.archive_binding(os_name, archive_bytes, member, export.encode(), FP.MEMBER)
                probe = Path(scratch) / target
                fp6.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                linked = inspect(probe, os_name, isa, parents[isa], nm, objdump)
                require(models.setdefault(isa, linked) == linked, f'{target}: native images differ')
                object_provenance(obj, os_name, isa, linked[0], linked[1][0], nm, objdump)
                runner_digest = {}
                if os_name != 'macos':
                    runner = directory / ('runner.exe' if os_name == 'windows' else 'runner')
                    require(inspect(runner, os_name, isa, parents[isa], nm, objdump) == linked,
                            f'{target}: runner differs')
                    runner_digest = {'runner_sha256': BINDER.sha256(runner.read_bytes())}
                report[target] = {
                    'archive_member_entry': index,
                    'archive_sha256': BINDER.sha256(archive_bytes),
                    'object_sha256': BINDER.sha256(member),
                    'relink_sha256': BINDER.sha256(probe.read_bytes()),
                    'code_sha256': BINDER.sha256(b''.join(linked[0])),
                    'call_site': linked[1][0],
                    'callee_delta': linked[2],
                    'fp6_neg': fp6_artifacts[target],
                    **runner_digest,
                }
    return report, models, parents, quadratics, coefficients


def check(build, nm, root, *, objdump='llvm-objdump', lld='ld.lld', lld_link='lld-link', ld64='ld64.lld'):
    report, models, parents, quadratics, coefficients = verify(build, nm, objdump, lld, lld_link, ld64)
    for path, source in (
        (MODEL, image_source(models)),
        (fp6.MODEL, fp6.image_source(parents)),
        (fp6.fp2.MODEL, fp6.fp2.image_source(quadratics)),
        (FP.IMAGE, FP.image_source(coefficients)),
    ):
        require((root / path).read_text() == source, f'{path}: rebuilt native image differs')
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
