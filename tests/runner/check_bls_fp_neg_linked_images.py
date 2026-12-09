#!/usr/bin/env python3
"""Bind BLS12-381 Fp negation and its modulus to the seven rebuilt artifacts."""

import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_x25519_add_linked_images as binder
import check_arm64_artifacts as artifacts
from check_arm64_artifacts import require

ROOT = Path(__file__).resolve().parents[2]
IMAGE = 'lean/Models/BlsFpNegImage.lean'
LEAF = 'crypto_bls_fp_neg'
EXPORTED = 'crypto_bls_sk_to_pk'
MEMBER = 'bls12381.o'
P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
CONSTANT = P.to_bytes(48, 'little')
LAYOUT = {'arm64': (183, 120), 'x86_64': (62, 136), 'riscv64': (243, 250)}


def signed(x, bits):
    return x - 2**bits if x >= 2**(bits - 1) else x


def chunks(path, entry, raw, isa, objdump):
    stop = entry + len(raw)
    output = subprocess.check_output(
        [objdump, "-d", "--no-show-raw-insn", f"--start-address={entry:#x}",
         f"--stop-address={stop:#x}", path], text=True)
    offsets = []
    for line in output.splitlines():
        match = re.match(r"^\s*([a-f0-9]+):\s+\S", line)
        if match:
            address = int(match[1], 16)
            if entry <= address < stop:
                offsets.append(address - entry)
    require(bool(offsets) and offsets[0] == 0, f"{path}: missing first instruction at {entry:#x}")
    sized = [raw[a:b] for a, b in zip(offsets, offsets[1:] + [len(raw)])]
    widths = {"arm64": range(4, 5), "riscv64": (2, 4), "x86_64": range(1, 16)}
    require(all(len(insn) in widths[isa] for insn in sized), f"{path}: invalid {isa} instruction widths")
    return sized


def modulus_addresses(code, entry, isa):
    hits = []
    pc = entry
    for index, insn in enumerate(code):
        if isa == 'x86_64':
            if len(insn) == 7 and insn[1] == 0x8b and insn[2] & 0xc7 == 5:
                delta, = struct.unpack_from('<i', insn, 3)
                hits.append((pc - entry, pc + 7 + delta))
        elif len(insn) == 4:
            op = int.from_bytes(insn, 'little')
            if isa == 'arm64' and op & 0x9f00001f == 0x10000010:
                hits.append((pc - entry, pc + signed(((op >> 5) & 0x7ffff) * 4 + ((op >> 29) & 3), 21)))
            if isa == 'riscv64' and op & 0xfff == 0x597:
                require(index + 1 < len(code) and len(code[index + 1]) == 4,
                        "RISC-V modulus AUIPC must be followed by a four-byte ADDI")
                addi = int.from_bytes(code[index + 1], 'little')
                require(addi & 0xfffff == 0x58593,
                        "RISC-V modulus ADDI uses an unexpected register or opcode")
                hits.append((pc - entry, pc + signed(op >> 12, 20) * 4096 + signed(addi >> 20, 12)))
        pc += len(insn)
    if isa == 'x86_64':
        require(len(hits) == 6 and [a - hits[0][1] for _, a in hits] == list(range(0, 48, 8)),
                "x86-64 modulus loads must cover six successive 64-bit limbs")
    else:
        require(len(hits) == 1,
                f"{isa}: expected one modulus address calculation")
    return hits[0]


def elf_executable_bytes(path, address, width):
    data = path.read_bytes()
    require(data[:6] == b"\x7fELF\x02\x01", f"{path}: expected little-endian ELF64")
    header = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    require(header[8] == 56, f"{path}: unexpected ELF program header width")
    views = []
    for i in range(header[9]):
        pos = header[4] + i * header[8]
        kind, flags, offset, va, _, extent, _, _ = struct.unpack_from("<IIQQQQQQ", data, pos)
        if kind == 1 and va <= address and address + width <= va + extent:
            require(flags & 7 == 5, f"{path}: expected a read-only executable segment")
            start = offset + address - va
            require(start + width <= len(data), f"{path}: executable mapping exceeds file size")
            views.append(data[start:start + width])
    require(len(views) == 1, f"{path}: expected a unique executable mapping at {address:#x}")
    return views[0]


def elf_constant(path, address):
    require(elf_executable_bytes(path, address, 48) == CONSTANT,
            f"{path}: incorrect linked modulus")


def section_constant(reader, path, isa, address):
    require(reader(path, isa, address, 48, leaf="modulus table") == CONSTANT,
            f"{path}: modulus bytes differ")


def relocs_at(path, entry, size, section, objdump):
    in_text = False
    result = []
    for line in subprocess.check_output([objdump, '-r', path], text=True).splitlines():
        hdr = re.fullmatch(r'RELOCATION RECORDS FOR \[([\w.]+)\]:', line)
        if hdr:
            in_text = hdr[1] == section
        elif in_text and line and not line.startswith('OFFSET'):
            match = re.fullmatch(r'([0-9a-f]+)\s+(\w+)\s+(\S+)', line)
            require(match is not None,
                    f"BLS Fp neg artifact mismatch: {(path, line)}")
            pos = int(match[1], 16)
            if entry <= pos < entry + size:
                result.append((pos - entry, match[2], match[3]))
    return result


def proof_bytes(code, isa, os_name):
    # Compare every byte except the immediate fields covered by the validated relocations.
    if isa == 'x86_64' and os_name == 'macos':
        return b''.join(i[:3] + bytes(4) if len(i) == 7 and i[1] == 0x8b and i[2] & 0xc7 == 5
                        else i for i in code)
    if isa != 'riscv64':
        return b''.join(code)
    offset, _ = modulus_addresses(code, 0, isa)
    raw = bytearray(b''.join(code))
    for pos, mask in ((offset, 0xfff), (offset + 4, 0xfffff)):
        op, = struct.unpack_from('<I', raw, pos)
        struct.pack_into('<I', raw, pos, op & mask)
    return bytes(raw)


def verify(build, nm, objdump, lld, lld_link, ld64, accelerated=False):
    outputs = {}
    models = {}
    with TemporaryDirectory() as scratch:
        for isa, (machine, size) in LAYOUT.items():
            if accelerated and isa == 'riscv64':
                continue
            member = 'bls12381x.o' if accelerated and isa == 'x86_64' else MEMBER
            artifacts.CORE_OBJECTS = tuple(
                'sha256x.o' if accelerated and name == 'sha256.o' else
                member if name == 'bls12381.o' else name
                for name in ('sha256.o', 'keccak.o', 'hmac.o', 'aes.o', 'secp256k1.o',
                             'chacha20.o', 'x25519.o', 'p256.o', 'sha512.o', 'ed25519.o', 'bls12381.o'))
            for os_name in ('linux',) if isa == 'riscv64' else ('linux', 'macos', 'windows'):
                target = f'{os_name}-{isa}'
                directory = build / target
                obj, arc = (directory / f for f in (member, 'libasm-crypto-sha.a' if accelerated else 'libasm-crypto.a'))
                archive = arc.read_bytes()
                obj_contents = obj.read_bytes()
                require(binder.archive_object(archive, member) == obj_contents,
                        f"{target}: archive member differs from the built object")
                export = ('_' if os_name == 'macos' else '') + EXPORTED
                index = binder.archive_binding(os_name, archive, obj_contents, export.encode(), member)
                section = '__text' if os_name == 'macos' else '.text'
                object_entry, _ = binder.symbol(obj, nm, leaf=LEAF)
                object_text = bytes(binder.object_text(objdump, obj, section))
                object_code = object_text[object_entry:object_entry + size]
                require(len(object_code) == size, f"{target}: short object symbol")
                object_chunks = chunks(obj, object_entry, object_code, isa, objdump)
                relocs = relocs_at(obj, object_entry, size, section, objdump)
                if isa == 'riscv64':
                    off, _ = modulus_addresses(object_chunks, object_entry, isa)
                    require([(o, kind) for o, kind, _ in relocs if kind != 'R_RISCV_RELAX'] == [
                        (off, 'R_RISCV_PCREL_HI20'), (off + 4, 'R_RISCV_PCREL_LO12_I')],
                            f"{target}: invalid modulus HI20/LO12 relocation pair")
                    require(all(o in (off, off + 4) for o, _, _ in relocs),
                            f"{target}: unexpected RISC-V code relocation")
                    symbols = dict((row.split()[-1], int(row.split()[0], 16)) for row in
                                   subprocess.check_output([nm, '-an', obj], text=True).splitlines()
                                   if re.match(r'^[0-9a-f]+ [a-zA-Z] ', row))
                    target_off = symbols[next(sym for o, kind, sym in relocs if kind == 'R_RISCV_PCREL_HI20')]
                    base_off = symbols[next(sym for o, kind, sym in relocs if kind == 'R_RISCV_PCREL_LO12_I')]
                    require(base_off == object_entry + off,
                            f"{target}: the low relocation must reference the high relocation site")
                elif os_name == 'macos' and isa == 'x86_64':
                    fields, off = [], 0
                    for instruction in object_chunks:
                        if len(instruction) == 7 and instruction[1] == 0x8b and instruction[2] & 0xc7 == 5:
                            fields.append(off + 3)
                        off += len(instruction)
                    require(sorted(relocs) == [(o, 'X86_64_RELOC_SIGNED', '_crypto_kzg_recover_cells_and_kzg_proofs')
                                              for o in fields],
                            f"{target}: unexpected Mach-O modulus relocations")
                    symbol_name = '_crypto_kzg_recover_cells_and_kzg_proofs'
                    symbols = [row.split() for row in subprocess.check_output([nm, '-n', obj], text=True).splitlines()]
                    anchors = [int(row[0], 16) for row in symbols if len(row) == 3 and row[-1] == symbol_name]
                    require(len(anchors) == 1, f"{target}: missing unique modulus relocation anchor")
                    destinations = [anchors[0] + struct.unpack_from('<i', object_text, object_entry + field)[0]
                                    for field in fields]
                    target_off = destinations[0]
                    require(destinations == [target_off + limb for limb in range(0, 48, 8)],
                            f"{target}: inconsistent modulus relocation addends")
                else:
                    require(not relocs,
                            f"BLS Fp neg artifact mismatch: {(target, relocs)}")
                    _, target_off = modulus_addresses(object_chunks, object_entry, isa)
                require(object_text[target_off:target_off + 48] == CONSTANT,
                        f"{target}: object modulus table differs")
                probe = Path(scratch) / target
                if os_name == 'linux':
                    argv = [lld, f'--entry={export}', '-Ttext=0x220000', '-o', probe, arc]
                    reader = lambda p: binder.loaded_code(p, machine, size, nm, leaf=LEAF)
                    constant_reader = elf_constant
                    runner = directory / ('runner-sha' if accelerated else 'runner')
                elif os_name == 'windows':
                    cpu = {'arm64': 'arm64', 'x86_64': 'x64'}[isa]
                    argv = [lld_link, f'/machine:{cpu}', f'/entry:{export}', '/subsystem:console',
                            '/nodefaultlib', '/timestamp:0', '/debug:dwarf', f'/out:{probe}', arc]
                    reader = lambda p: binder.pe_code(p, isa, size, nm, leaf=LEAF)
                    constant_reader = lambda p, a: section_constant(binder.pe_code_at, p, isa, a)
                    runner = directory / ('runner-sha.exe' if accelerated else 'runner.exe')
                else:
                    argv = [ld64, '-arch', isa, '-platform_version', 'macos', '12.0', '12.0',
                            '-no_uuid', '-e', export, '-u', export, '-o', probe, arc]
                    reader = lambda p: binder.macho_code(p, isa, size, nm, leaf=LEAF)
                    constant_reader = lambda p, a: section_constant(binder.macho_code_at, p, isa, a)
                    runner = None
                subprocess.run(argv, check=True)
                linked_address, linked = reader(probe)
                probe_chunks = chunks(probe, linked_address, linked, isa, objdump)
                require(proof_bytes(probe_chunks, isa, os_name) == proof_bytes(object_chunks, isa, os_name),
                        f"{target}: linked bytes differ from the object outside the validated relocations")
                ref_off, constant_address = modulus_addresses(probe_chunks, linked_address, isa)
                constant_reader(probe, constant_address)
                suffix = {}
                if isa == "riscv64":
                    # The final compressed RET can fetch four bytes, without decoding the upper halfword.
                    obj_suffix = object_text[object_entry + size:object_entry + size + 2]
                    linked_suffix = elf_executable_bytes(probe, linked_address + size, 2)
                    require(len(obj_suffix) == 2, f"{target}: object lacks the return fetch suffix")
                    # Linker relaxation may change adjacent padding. The proof does not constrain its value.
                    suffix["object_return_fetch_suffix"] = obj_suffix.hex()
                    suffix["relink_return_fetch_suffix"] = linked_suffix.hex()
                if runner is not None:
                    actual_address, actual = reader(runner)
                    require(actual == linked,
                            f"BLS Fp neg artifact mismatch: {(target, 'runner differs from relink')}")
                    _, actual_const = modulus_addresses(probe_chunks, actual_address, isa)
                    constant_reader(runner, actual_const)
                    if isa == "riscv64":
                        fetched = elf_executable_bytes(runner, actual_address + size, 2)
                        suffix["runner_return_fetch_suffix"] = fetched.hex()
                delta = constant_address - linked_address
                require(models.setdefault(isa, (probe_chunks, delta)) == (probe_chunks, delta),
                        f"{target}: native code or modulus placement differs across operating systems")
                outputs[target] = {
                    'archive_member_entry': index, 'object_sha256': binder.sha256(obj_contents),
                    'archive_sha256': binder.sha256(archive), 'relink_sha256': binder.sha256(probe.read_bytes()),
                    'code_sha256': binder.sha256(linked), 'modulus_delta': delta, 'first_reference_offset': ref_off,
                    'modulus_sha256': binder.sha256(CONSTANT),
                    **suffix,
                    **({'runner_sha256': binder.sha256(runner.read_bytes())} if runner is not None else {}),
                }
    return outputs, models


def image_source(models):
    source = ['namespace Crypto.BlsFpNeg']
    for isa, declaration in {'arm64': 'arm64', 'x86_64': 'x86', 'riscv64': 'riscv'}.items():
        code, delta = models[isa]
        source.extend(['', f'def {declaration}ModulusOffset : Nat := {delta}',
                       f'def {declaration}Instructions : List (Array UInt8) := ['])
        source.extend('  #[' + ', '.join(f'0x{b:02x}' for b in insn) + '],' for insn in code[:-1])
        source.append('  #[' + ', '.join(f'0x{b:02x}' for b in code[-1]) + ']')
        source.append(']')
    return '\n'.join(source + ['', 'end Crypto.BlsFpNeg', ''])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", accelerated=False):
    receipt, models = verify(build, nm, objdump, lld, lld_link, ld64, accelerated)
    if accelerated:
        _, baseline = verify(build, nm, objdump, lld, lld_link, ld64)
        require(all(models[isa] == baseline[isa] for isa in models),
                "accelerated legacy code or modulus differs from baseline")
        models = baseline
    require((root / IMAGE).read_text(encoding="utf-8") == image_source(models),
            "BLS Fp neg linked images differ from the checked Lean source")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--lld-link", default="lld-link")
    parser.add_argument("--ld64-lld", default="ld64.lld")
    parser.add_argument("--accelerated", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, ROOT, objdump=args.objdump,
                           lld=args.lld, lld_link=args.lld_link, ld64=args.ld64_lld, accelerated=args.accelerated),
                     indent=2, sort_keys=True))
