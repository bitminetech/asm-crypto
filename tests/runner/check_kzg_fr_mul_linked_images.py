#!/usr/bin/env python3
"""Bind BLS12-381 scalar Montgomery multiplication and its modulus record to the seven rebuilt artifacts."""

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
from check_arm64_artifacts import require
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at

ROOT = Path(__file__).resolve().parents[2]
IMAGE = 'lean/Models/KzgFrMulImage.lean'
LEAF = 'crypto_kzg_fr_mul'
EXPORTED = 'crypto_kzg_recover_cells_and_kzg_proofs'
MEMBER = 'bls12381.o'
P = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
INVERSE = 0xfffffffeffffffff
CONSTANT = P.to_bytes(32, 'little') + INVERSE.to_bytes(8, 'little')
LAYOUT = {'arm64': (183, 876), 'x86_64': (62, 1032), 'riscv64': (243, 1230)}


def signed(x, bits):
    return x - 2**bits if x >= 2**(bits - 1) else x


def x86_rip_field(insn):
    """Displacement fields of the concrete qword loads, multiplies and subtracts."""
    if not insn or not 0x48 <= insn[0] <= 0x4f:
        return None
    if len(insn) == 7 and insn[1] in (0x8b, 0x2b, 0x1b) and insn[2] & 0xc7 == 5:
        return 3
    if len(insn) == 8 and insn[1:3] == b"\x0f\xaf" and insn[3] & 0xc7 == 5:
        return 4
    return None


def modulus_addresses(code, entry, isa):
    hits = []
    pc = entry
    for index, insn in enumerate(code):
        if isa == 'x86_64':
            field = x86_rip_field(insn)
            if field is not None:
                delta, = struct.unpack_from('<i', insn, field)
                hits.append((pc - entry, pc + len(insn) + delta))
        elif len(insn) == 4:
            op = int.from_bytes(insn, 'little')
            if isa == 'arm64' and op & 0x9f00001f == 0x1000000e:
                hits.append((pc - entry, pc + signed(((op >> 5) & 0x7ffff) * 4 + ((op >> 29) & 3), 21)))
            if isa == 'riscv64' and op & 0xfff == 0xb97:
                require(index + 1 < len(code) and len(code[index + 1]) == 4,
                        "RISC-V modulus AUIPC must be followed by a four-byte ADDI")
                addi = int.from_bytes(code[index + 1], 'little')
                require(addi & 0xfffff == 0xb8b93,
                        "RISC-V modulus ADDI uses an unexpected register or opcode")
                hits.append((pc - entry, pc + signed(op >> 12, 20) * 4096 + signed(addi >> 20, 12)))
        pc += len(insn)
    if isa == 'x86_64':
        require(len(hits) == 24, "x86-64 requires five reads per round and four for final reduction")
        base = hits[0][1] - 32
        require([a - base for _, a in hits] == 4 * [32, 0, 8, 16, 24] + [0, 8, 16, 24],
                "x86-64 modulus record references differ")
        return hits[0][0], base
    else:
        require(len(hits) == 1,
                f"{isa}: expected one modulus address calculation")
    return hits[0]


def elf_constant(path, address):
    require(elf_executable_bytes(path, address, len(CONSTANT)) == CONSTANT,
            f"{path}: incorrect linked modulus")


def section_constant(reader, path, isa, address):
    require(reader(path, isa, address, len(CONSTANT), leaf="modulus table") == CONSTANT,
            f"{path}: modulus bytes differ")


def proof_bytes(code, isa, os_name):
    # Compare every byte except the immediate fields covered by the validated relocations.
    if isa == 'x86_64' and os_name == 'macos':
        return b''.join(insn[:field] + bytes(4) if (field := x86_rip_field(insn)) is not None
                        else insn for insn in code)
    if isa != 'riscv64':
        return b''.join(code)
    offset, _ = modulus_addresses(code, 0, isa)
    raw = bytearray(b''.join(code))
    for pos, mask in ((offset, 0xfff), (offset + 4, 0xfffff)):
        op, = struct.unpack_from('<I', raw, pos)
        struct.pack_into('<I', raw, pos, op & mask)
    return bytes(raw)


def verify(build, nm, objdump, lld, lld_link, ld64):
    outputs = {}
    models = {}
    with TemporaryDirectory() as scratch:
        for isa, (machine, size) in LAYOUT.items():
            platforms = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for os_name, variant in ((os, suffix) for os in platforms for suffix in variants):
                target = f"{os_name}-{isa}{variant}"
                directory = build / f"{os_name}-{isa}"
                member = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
                obj = directory / member
                arc = directory / f"libasm-crypto{variant}.a"
                archive = arc.read_bytes()
                obj_contents = obj.read_bytes()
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
                        field = x86_rip_field(instruction)
                        if field is not None:
                            fields.append(off + field)
                        off += len(instruction)
                    require(sorted(relocs) == [(o, 'X86_64_RELOC_SIGNED', '_crypto_kzg_recover_cells_and_kzg_proofs')
                                              for o in fields],
                            f"{target}: unexpected Mach-O modulus relocations")
                    target_off = object_text.find(CONSTANT)
                    require(target_off >= 0 and target_off == object_text.rfind(CONSTANT),
                            f"{target}: expected one canonical modulus table in the object")
                else:
                    require(not relocs,
                            f"KZG Fr mul artifact mismatch: {(target, relocs)}")
                    _, target_off = modulus_addresses(object_chunks, object_entry, isa)
                require(object_text[target_off:target_off + len(CONSTANT)] == CONSTANT,
                        f"{target}: object modulus table differs")
                probe = Path(scratch) / target
                if os_name == 'linux':
                    argv = [lld, f'--entry={export}', '-Ttext=0x220000', '-o', probe, arc]
                    reader = lambda p: binder.loaded_code(p, machine, size, nm, leaf=LEAF)
                    constant_reader = elf_constant
                    runner = directory / f"runner{variant}"
                elif os_name == 'windows':
                    cpu = {'arm64': 'arm64', 'x86_64': 'x64'}[isa]
                    argv = [lld_link, f'/machine:{cpu}', f'/entry:{export}', '/subsystem:console',
                            '/nodefaultlib', '/timestamp:0', '/debug:dwarf', f'/out:{probe}', arc]
                    reader = lambda p: binder.pe_code(p, isa, size, nm, leaf=LEAF)
                    constant_reader = lambda p, a: section_constant(binder.pe_code_at, p, isa, a)
                    runner = directory / f"runner{variant}.exe"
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
                    suffix["object_return_fetch_suffix"] = obj_suffix.hex()
                    suffix["relink_return_fetch_suffix"] = linked_suffix.hex()
                if runner is not None:
                    actual_address, actual = reader(runner)
                    require(actual == linked,
                            f"KZG Fr mul artifact mismatch: {(target, 'runner differs from relink')}")
                    _, actual_const = modulus_addresses(probe_chunks, actual_address, isa)
                    constant_reader(runner, actual_const)
                    if isa == "riscv64":
                        fetched = elf_executable_bytes(runner, actual_address + size, 2)
                        require(fetched == linked_suffix, f"{target}: runner fetch suffix differs from relink")
                        suffix["runner_return_fetch_suffix"] = fetched.hex()
                delta = constant_address - linked_address
                require(models.setdefault(isa, (probe_chunks, delta, suffix.get("relink_return_fetch_suffix"))) ==
                        (probe_chunks, delta, suffix.get("relink_return_fetch_suffix")),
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
    source = ['namespace Crypto.Kzg.FrMul']
    for isa, declaration in {'arm64': 'arm64', 'x86_64': 'x86', 'riscv64': 'riscv'}.items():
        code, delta, suffix = models[isa]
        source.extend(['', f'def {declaration}ModulusOffset : Nat := {delta}',
                       f'def {declaration}Instructions : List (Array UInt8) := ['])
        source.extend('  #[' + ', '.join(f'0x{b:02x}' for b in insn) + '],' for insn in code[:-1])
        source.append('  #[' + ', '.join(f'0x{b:02x}' for b in code[-1]) + ']')
        source.append(']')
    fetch_bytes = ', '.join(f'0x{byte:02x}' for byte in bytes.fromhex(suffix))
    source.extend(['', f'def riscvFetchSuffix : Array UInt8 := #[{fetch_bytes}]'])
    return '\n'.join(source + ['', 'end Crypto.Kzg.FrMul', ''])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld"):
    receipt, models = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / IMAGE).read_text(encoding="utf-8") == image_source(models),
            "KZG Fr mul linked images differ from the checked Lean source")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--lld-link", default="lld-link")
    parser.add_argument("--ld64-lld", default="ld64.lld")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, model = verify(args.build, args.nm, args.objdump, args.lld, args.lld_link, args.ld64_lld)
        args.generate.write_text(image_source(model))
        print(json.dumps(report, indent=2, sort_keys=True))
        sys.exit(0)
    print(json.dumps(check(args.build, args.nm, ROOT, objdump=args.objdump,
                           lld=args.lld, lld_link=args.lld_link, ld64=args.ld64_lld),
                     indent=2, sort_keys=True))
