#!/usr/bin/env python3
"""Check the staged, disjoint-output Fp multiplication candidate against an external pin.

This emits candidate evidence only. The legacy callable entry and its callers must
be migrated before the project's registered primitive can use this evidence.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare_arm64_equal_review import source_paths, source_digest
from prepare_riscv64_sail_profile import model_pin

ROOT = Path(__file__).resolve().parents[2]
EXPECTED = ROOT / 'tests/runner/lean/BlsFpMulStandardExpected.lean'
OUT = ROOT / 'build/verification/bls-fp-mul-standard-candidate'
ROOTS = (
    ('ARM', 'Proofs.BlsFpMul.ARMStandardEqual', 'CheckBlsFpMulStandardARM.lean'),
    ('RISCV', 'Proofs.BlsFpMul.RISCVStandardEqual', 'CheckBlsFpMulStandardRISCV.lean'),
    ('X86', 'Proofs.BlsFpMul.X86StandardEqual', 'CheckBlsFpMulStandardX86.lean'),
    ('X86ADX', 'Proofs.BlsFpMul.X86ADXEqual', 'CheckBlsFpMulStandardX86ADX.lean'),
)


def raw(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def selected_manifest():
    paths = set(source_paths(ROOT))
    for isa in ('x86_64', 'riscv64'):
        paths.update((ROOT / 'asm/core' / isa).rglob('*.s'))
    if any(p.is_symlink() or not p.is_file() or not p.resolve().is_relative_to(ROOT) for p in paths):
        raise ValueError('semantic closure requires regular files within checkout')
    sources = {p.relative_to(ROOT).as_posix(): source_digest(ROOT, p) for p in sorted(paths)}
    arm = subprocess.check_output(['git', '-C', str(ROOT), 'ls-files', '--stage', '--', 'lean/Imports/arm64'], text=True).split()
    if len(arm) != 4 or arm[0] != '160000' or arm[2] != '0':
        raise ValueError('ARM64 ISA gitlink missing')
    return {'schema': 1, 'candidate': 'crypto_bls_fp_mul_standard',
            'expected_statement': EXPECTED.read_text(), 'source_closure_sha256': sha(raw(sources)),
            'arm64_isa_commit': arm[1], 'sail_model_commit': model_pin(ROOT),
            'lean_dependencies': json.loads((ROOT / 'lake-manifest.json').read_text())}


def run(label, command):
    print(label, flush=True)
    with (OUT / (label + '.log')).open('w') as log:
        subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('prepare', 'check'))
    parser.add_argument('--pin', type=Path, help='independently selected manifest file')
    parser.add_argument('--pin-sha256', help='independently selected SHA-256 of exact manifest bytes')
    args = parser.parse_args()
    selected = raw(selected_manifest())
    if args.mode == 'prepare':
        sys.stdout.buffer.write(selected)
        return
    if args.pin is None or args.pin_sha256 is None:
        parser.error('check requires an external --pin and --pin-sha256')
    external = args.pin.read_bytes()
    if len(args.pin_sha256) != 64 or sha(external) != args.pin_sha256 or external != selected:
        raise ValueError('independently selected statement or source closure differs')
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / 'candidate.json').unlink(missing_ok=True)
    version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=ROOT, text=True)
    if 'version 4.29.1' not in version:
        raise ValueError('Lean 4.29.1 is required for fresh kernel replay')
    run('dependencies', ['python3', '-I', 'tests/runner/check_lean_dependencies.py'])
    run('sail-model', ['python3', '-I', 'tests/runner/prepare_riscv64_sail_profile.py', '--check'])
    run('sail-decode', ['python3', '-I', 'tests/runner/generate_riscv64_sail_decode.py',
                        '--output', 'lean', '--module-prefix', 'Proofs.RISCV64.Generated',
                        '--image', 'bls-fp-mul-standard', '--check'])
    run('images', ['python3', '-I', 'tests/runner/check_bls_fp_mul_standard_images.py'])
    run('legacy-images', ['python3', '-I', 'tests/runner/check_bls_fp_mul_linked_images.py'])
    run('lean-build', ['lake', 'build', *('+' + module + ':olean' for _, module, _ in ROOTS)])
    with tempfile.TemporaryDirectory(prefix='bls-fp-mul-expected-') as temp:
        expected = Path(temp) / 'Expected.lean'
        expected.write_text(json.loads(external)['expected_statement'])
        run('external-statement', ['lake', 'env', 'lean', '--tstack=400000', str(expected)])
    for name, module, audit in ROOTS:
        run(name + '-axioms', ['lake', 'env', 'lean', '--tstack=400000', 'tests/runner/lean/' + audit])
        run(name + '-kernel', ['python3', '-I', 'tests/runner/replay_audited_proofs.py', module,
                               str(OUT / (name + '-axioms.log')), '--lean-thread-stack-kb', '400000'])
    mount = str(ROOT) + ':/src'
    for isa in ('x86_64', 'arm64', 'riscv64'):
        run('native-vectors-' + isa, ['sudo', '-n', 'docker', 'run', '--rm', '--user',
                           f'{os.getuid()}:{os.getgid()}', '-v', mount,
                           'asm-crypto-fv-pinned', 'python3', '-I',
                           'tests/runner/test_bls_fp_mul_standard_native.py', '--isa', isa])
    (OUT / 'candidate.json').write_bytes(raw({'schema': 1, 'pin_sha256': args.pin_sha256,
        'roots': [module for _, module, _ in ROOTS], 'baseline_artifacts': 7,
        'adx_x86_artifacts': 3, 'native_vector_profiles': 4, 'status': 'passed',
        'registered_primitive': False}))
    print('PASS staged candidate; legacy callers still require migration')


if __name__ == '__main__':
    main()
