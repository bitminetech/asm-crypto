#!/usr/bin/env python3
"""Bind BLS12-381 Fr addition and its modulus to the thirteen rebuilt profiles."""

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

ROOT = Path(__file__).resolve().parents[2]
IMAGE = 'lean/Models/KzgFrAddImage.lean'
LEAF = 'crypto_kzg_fr_add'
EXPORTED = 'crypto_kzg_recover_cells_and_kzg_proofs'
CALLERS = {
    "crypto_kzg_fft": 1,
    "crypto_kzg_evaluate": 1,
    "crypto_kzg_quotient_in_domain": 1,
    "crypto_kzg_verify_cell_kzg_proof_batch": 2,
}
P = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
CONSTANT = P.to_bytes(32, 'little')
LAYOUT = {'arm64': (183, 96), 'x86_64': (62, 104), 'riscv64': (243, 310)}


def call_sites(path, isa, entry, nm, objdump):
    """Require the four direct caller marks to reach the resolved native leaf."""
    symbol_table = subprocess.check_output([nm, "-n", path], text=True)
    symbols = {fields[-1].removeprefix("_"): int(fields[0], 16)
               for row in symbol_table.splitlines()
               if len(fields := row.split()) == 3 and fields[1].lower() == "t"}
    sites = {}
    opcode = {"x86_64": "callq?", "arm64": "bl", "riscv64": "jal"}[isa]
    branch = re.compile(rf"^\s*([0-9a-f]+):\s+{opcode}\s+(?:ra,\s*)?(0x[0-9a-f]+)\b", re.M)
    for caller, count in CALLERS.items():
        first = symbols[caller]
        stop = min(addr for name, addr in symbols.items() if addr > first and name.startswith("crypto_"))
        asm = subprocess.check_output(
            [objdump, "-d", "--no-show-raw-insn", f"--start-address={first:#x}",
             f"--stop-address={stop:#x}", path], text=True)
        calls = [int(match[1], 16) - first for match in branch.finditer(asm)
                 if int(match[2], 16) == entry]
        require(len(calls) == count, f"{path}: incorrect Fr addition call marks in {caller}")
        sites[caller] = calls
    return sites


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
            if len(insn) == 7 and insn[1] in (0x2b, 0x1b) and insn[2] & 0xc7 == 5:
                delta, = struct.unpack_from('<i', insn, 3)
                hits.append((pc - entry, pc + 7 + delta))
        elif len(insn) == 4:
            op = int.from_bytes(insn, 'little')
            if isa == 'arm64' and op & 0x9f00001f == 0x1000000c:
                hits.append((pc - entry, pc + signed(((op >> 5) & 0x7ffff) * 4 + ((op >> 29) & 3), 21)))
            if isa == 'riscv64' and op & 0xfff == 0x517:
                require(index + 1 < len(code) and len(code[index + 1]) == 4,
                        "RISC-V modulus AUIPC must be followed by a four-byte ADDI")
                addi = int.from_bytes(code[index + 1], 'little')
                require(addi & 0xfffff == 0x50513,
                        "RISC-V modulus ADDI uses an unexpected register or opcode")
                hits.append((pc - entry, pc + signed(op >> 12, 20) * 4096 + signed(addi >> 20, 12)))
        pc += len(insn)
    if isa == 'x86_64':
        require(len(hits) == 4 and [a - hits[0][1] for _, a in hits] == list(range(0, 32, 8)),
                "x86-64 modulus loads must cover four successive 64-bit limbs")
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
    require(elf_executable_bytes(path, address, 32) == CONSTANT,
            f"{path}: incorrect linked modulus")


def section_constant(reader, path, isa, address):
    require(reader(path, isa, address, 32, leaf="modulus table") == CONSTANT,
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
                    f"KZG Fr add artifact mismatch: {(path, line)}")
            pos = int(match[1], 16)
            if entry <= pos < entry + size:
                result.append((pos - entry, match[2], match[3]))
    return result


def proof_bytes(code, isa, os_name):
    # Compare every byte except the immediate fields covered by the validated relocations.
    if isa == 'x86_64' and os_name == 'macos':
        return b''.join(i[:3] + bytes(4) if len(i) == 7 and i[1] in (0x2b, 0x1b) and i[2] & 0xc7 == 5
                        else i for i in code)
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
                        if len(instruction) == 7 and instruction[1] in (0x2b, 0x1b) and instruction[2] & 0xc7 == 5:
                            fields.append(off + 3)
                        off += len(instruction)
                    require(sorted(relocs) == [(o, 'X86_64_RELOC_SIGNED', '_crypto_kzg_recover_cells_and_kzg_proofs')
                                              for o in fields],
                            f"{target}: unexpected Mach-O modulus relocations")
                    anchors = [int(parts[0], 16) for row in subprocess.check_output(
                        [nm, '-n', obj], text=True).splitlines()
                        if len(parts := row.split()) == 3 and parts[1:] == ['T', export]]
                    require(len(anchors) == 1, f"{target}: expected one relocation target symbol")
                    targets = [anchors[0] + struct.unpack_from('<i', object_text, object_entry+off)[0]
                               for off in fields]
                    target_off = targets[0]
                    require(targets == list(range(target_off, target_off + 32, 8)),
                            f"{target}: relocated reads do not cover the modulus limbs")
                else:
                    require(not relocs,
                            f"KZG Fr add artifact mismatch: {(target, relocs)}")
                    _, target_off = modulus_addresses(object_chunks, object_entry, isa)
                require(object_text[target_off:target_off + 32] == CONSTANT,
                        f"{target}: object modulus table differs")
                probe = Path(scratch) / target
                if os_name == 'linux':
                    argv = [lld, f'--entry={export}', '-Ttext=0x220000', '-o', probe, arc]
                    reader = lambda p: binder.loaded_code(p, machine, size, nm, leaf=LEAF)
                    constant_reader = elf_constant
                    runner = directory / f'runner{variant}'
                elif os_name == 'windows':
                    cpu = {'arm64': 'arm64', 'x86_64': 'x64'}[isa]
                    argv = [lld_link, f'/machine:{cpu}', f'/entry:{export}', '/subsystem:console',
                            '/nodefaultlib', '/timestamp:0', '/debug:dwarf', f'/out:{probe}', arc]
                    reader = lambda p: binder.pe_code(p, isa, size, nm, leaf=LEAF)
                    constant_reader = lambda p, a: section_constant(binder.pe_code_at, p, isa, a)
                    runner = directory / f'runner{variant}.exe'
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
                marks = call_sites(probe, isa, linked_address, nm, objdump)
                suffix = {}
                if isa == "riscv64":
                    # The final compressed RET can fetch four bytes, without decoding the upper halfword.
                    obj_suffix = object_text[object_entry + size:object_entry + size + 2]
                    linked_suffix = elf_executable_bytes(probe, linked_address + size, 2)
                    require(len(obj_suffix) == 2, f"{target}: object lacks the return fetch suffix")
                    require(obj_suffix == linked_suffix == bytes.fromhex("0100"),
                            f"{target}: incorrect compressed return fetch suffix")
                    suffix["object_return_fetch_suffix"] = obj_suffix.hex()
                    suffix["relink_return_fetch_suffix"] = linked_suffix.hex()
                if runner is not None:
                    actual_address, actual = reader(runner)
                    require(actual == linked,
                            f"KZG Fr add artifact mismatch: {(target, 'runner differs from relink')}")
                    require(call_sites(runner, isa, actual_address, nm, objdump) == marks,
                            f"{target}: runner caller marks differ")
                    _, actual_const = modulus_addresses(probe_chunks, actual_address, isa)
                    constant_reader(runner, actual_const)
                    if isa == "riscv64":
                        fetched = elf_executable_bytes(runner, actual_address + size, 2)
                        require(fetched == linked_suffix, f"{target}: runner return fetch suffix differs")
                        suffix["runner_return_fetch_suffix"] = fetched.hex()
                delta = constant_address - linked_address
                require(models.setdefault(isa, (probe_chunks, delta)) == (probe_chunks, delta),
                        f"{target}: native code or modulus placement differs across profiles")
                outputs[target] = {
                    'archive_member': member,
                    'object_entry': object_entry,
                    'relink_entry': linked_address,
                    'call_sites': marks,
                    'archive_member_entry': index, 'object_sha256': binder.sha256(obj_contents),
                    'archive_sha256': binder.sha256(archive), 'relink_sha256': binder.sha256(probe.read_bytes()),
                    'code_sha256': binder.sha256(linked), 'modulus_delta': delta, 'first_reference_offset': ref_off,
                    'modulus_sha256': binder.sha256(CONSTANT),
                    **suffix,
                    **({'runner_sha256': binder.sha256(runner.read_bytes())} if runner is not None else {}),
                }
    return outputs, models


def image_source(models):
    source = ['namespace Crypto.Kzg.FrAdd']
    for isa, declaration in {'arm64': 'arm64', 'x86_64': 'x86', 'riscv64': 'riscv'}.items():
        code, delta = models[isa]
        source.extend(['', f'def {declaration}ModulusOffset : Nat := {delta}',
                       f'def {declaration}Instructions : List (Array UInt8) := ['])
        source.extend('  #[' + ', '.join(f'0x{b:02x}' for b in insn) + '],' for insn in code[:-1])
        source.append('  #[' + ', '.join(f'0x{b:02x}' for b in code[-1]) + ']')
        source.append(']')
    source.extend(['', 'def riscvFetchSuffix : List UInt8 := [0x01, 0x00]'])
    return '\n'.join(source + ['', 'end Crypto.Kzg.FrAdd', ''])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld"):
    receipt, models = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / IMAGE).read_text(encoding="utf-8") == image_source(models),
            "KZG Fr add linked images differ from the checked Lean source")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--lld-link", default="lld-link")
    parser.add_argument("--ld64-lld", default="ld64.lld")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, ROOT, objdump=args.objdump,
                           lld=args.lld, lld_link=args.lld_link, ld64=args.ld64_lld),
                     indent=2, sort_keys=True))
