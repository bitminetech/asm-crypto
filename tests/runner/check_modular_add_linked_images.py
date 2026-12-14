import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import check_arm64_artifacts as artifacts
from check_arm64_artifacts import archive_object, require
from check_hmac_linked_images import read_images
from check_x25519_add_linked_images import macho_code, object_code, pe_code, sha256
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/ModularAddImage.lean"

TARGETS = {'arm64': ('ARM64', 183), 'x86_64': ('X86_64', 62), 'riscv64': ('RISCV64', 243)}
ROUTINES = {'p256': 'crypto_p256_mod_add', 'secp256k1': 'crypto_secp256k1_mod_add', 'ed25519': 'crypto_ed25519_scalar_add'}


def source_bytes(source, namespace):
    match = re.search(rf'^namespace (?:[A-Za-z0-9_.]+\.)?{namespace}\n\ndef instructions : List \(Array UInt8\) := \[(.*?)^\]', source,
                      re.M | re.S)
    require(match is not None, f'missing {namespace} modular instruction image')
    return bytes(int(v, 16) for v in re.findall(r'0x([0-9a-f]{2})\b', match[1]))


def elf_code(path, machine, size, nm, leaf, tail):
    address, data = read_images(path, nm, machine, 0, 0, {'leaf': (leaf, 't')},
                               extended={'leaf': (size, size + tail)} if tail else {})['leaf']
    require(len(data) == size + tail, f'{path}: exact linked extent differs')
    return address, data[:size], data[size:]


def check_leaf(build, nm, root, *, kind, image, leaf, accelerated=False):
    source = (root / image).read_text()
    member = f'{kind}.o'
    exported = f'crypto_{kind}_public_key'
    code = {}
    with TemporaryDirectory() as scratch:
        for isa, (namespace, machine) in TARGETS.items():
            if accelerated and isa == "riscv64":
                continue
            expected = source_bytes(source, namespace)
            size = len(expected)
            oses = ('linux',) if isa == 'riscv64' else ('linux', 'macos', 'windows')
            for os_name in oses:
                target = f'{os_name}-{isa}'
                directory = build / target
                obj = directory / member
                library = directory / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                artifacts.CORE_OBJECTS = tuple(
                    "sha256x.o" if accelerated and name == "sha256.o" else
                    "bls12381x.o" if accelerated and isa == "x86_64" and name == "bls12381.o" else name
                    for name in ("sha256.o", "keccak.o", "hmac.o", "aes.o", "secp256k1.o",
                                 "chacha20.o", "x25519.o", "p256.o", "sha512.o", "ed25519.o", "bls12381.o"))
                raw = library.read_bytes()
                object_bytes = obj.read_bytes()
                require(archive_object(raw, member) == object_bytes, f'{target}: object differs from archive')
                symbol = f'_{exported}' if os_name == 'macos' else exported
                binding = archive_binding(os_name, raw, object_bytes, symbol.encode(), member)
                obj_start, obj_code = object_code(obj, os_name, size, nm, 'llvm-objdump', leaf=leaf)
                require(obj_code == expected, f'{target}: {leaf} object code differs')
                isolated = Path(scratch) / target
                record = {'archive_entry': binding, 'object_entry': obj_start, 'archive_sha256': sha256(raw),
                          'object_sha256': sha256(object_bytes), 'code_sha256': sha256(expected), 'code_size': size}
                if os_name == 'linux':
                    runner = directory / ("runner-sha" if accelerated else "runner")
                    need_tail = int(isa == 'riscv64') * 2
                    address, runner_code, suffix = elf_code(runner, machine, size, nm, leaf, need_tail)
                    require(runner_code == expected, f'{target}: {leaf} runner code differs')
                    record.update(runner_entry=address, runner_sha256=sha256(runner.read_bytes()), suffix=suffix.hex())
                    command = ['ld.lld', f'--entry={exported}', '-Ttext=0x220000', '-o', isolated, library]
                    subprocess.run(command, check=True, capture_output=True)
                    linked_address, linked, linked_suffix = elf_code(isolated, machine, size, nm, leaf, need_tail)
                    record.update(relink_suffix=linked_suffix.hex())
                elif os_name == 'windows':
                    runner = directory / ("runner-sha.exe" if accelerated else "runner.exe")
                    address, runner_code = pe_code(runner, isa, size, nm, leaf=leaf)
                    require(runner_code == expected, f'{target}: {leaf} runner code differs')
                    record.update(runner_entry=address, runner_sha256=sha256(runner.read_bytes()))
                    cpu = 'arm64' if isa == 'arm64' else 'x64'
                    command = ['lld-link', f'/machine:{cpu}', f'/entry:{exported}', '/subsystem:console',
                               '/nodefaultlib', '/timestamp:0', '/debug:dwarf', f'/out:{isolated}', library]
                    subprocess.run(command, check=True, capture_output=True)
                    linked_address, linked = pe_code(isolated, isa, size, nm, leaf=leaf)
                else:
                    command = ['ld64.lld', '-arch', isa, '-platform_version', 'macos', '12.0', '12.0',
                               '-no_uuid', '-e', symbol, '-u', symbol, '-o', isolated, library]
                    subprocess.run(command, check=True, capture_output=True)
                    linked_address, linked = macho_code(isolated, isa, size, nm, leaf=leaf)
                require(linked == expected, f'{target}: {leaf} relinked code differs')
                record.update(relink_entry=linked_address, relink_sha256=sha256(isolated.read_bytes()))
                if leaf in ("crypto_secp256k1_mod_add", "crypto_secp256k1_mod_sub", "crypto_secp256k1_mod_mul"):
                    if leaf == "crypto_secp256k1_mod_add":
                        from check_secp256k1_mod_add_callers import check as check_calls
                    elif leaf == "crypto_secp256k1_mod_mul":
                        from check_secp256k1_mod_mul_callers import check as check_calls
                    else:
                        from check_secp256k1_mod_sub_callers import check as check_calls
                    record["relink_calls"] = check_calls(isolated, os_name, isa, linked_address)
                    if os_name != "macos":
                        record["runner_calls"] = check_calls(runner, os_name, isa, address)
                code[target] = record
    return code


def check(build, nm="llvm-nm", root=ROOT, *, kind):
    if kind in ("ed25519", "secp256k1"):
        image = "lean/Models/Ed25519ScalarAddImage.lean"
        baseline = check_leaf(build, nm, root, kind=kind, image=image, leaf=ROUTINES[kind])
        accelerated = check_leaf(build, nm, root, kind=kind, image=image, leaf=ROUTINES[kind], accelerated=True)
        return {**baseline, **{f"{name}-sha": value for name, value in accelerated.items()}}
    return check_leaf(build, nm, root, kind=kind, image=IMAGE, leaf=ROUTINES[kind])


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description="Check the three linked modular-add implementations")
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps({kind: check(args.build, kind=kind) for kind in ROUTINES}, indent=2, sort_keys=True))
