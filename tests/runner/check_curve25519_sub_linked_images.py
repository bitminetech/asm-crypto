#!/usr/bin/env python3
"""Bind both Curve25519 field-subtraction routines to each target's linked image and archive."""

import argparse
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
from check_hmac_linked_images import read_images
from check_keccak_linked_images import sha256
from check_x86_sha256_artifacts import archive_binding

IMAGE = "lean/Models/Curve25519SubImage.lean"
SAIL_CALL = "lean/Proofs/Curve25519Sub/RISCV64Equal.lean"
SYMBOLS = {"x25519": ("crypto_x25519_sub", "crypto_x25519"),
           "ed25519": ("crypto_ed25519_fe_sub", "crypto_ed25519_public_key")}
TARGETS = {
    "arm64": ("ARM64", 84, 183, 0xaa64),
    "x86_64": ("X86_64", 76, 62, 0x8664),
    "riscv64": ("RISCV64", 200, 243, None),
}


def symbol_bytes_macho(path, isa, size, nm, symbol, *, symbol_kind="t"):
    data = path.read_bytes()
    magic, cpu, subtype, kind, commands, byte_count, _, _ = struct.unpack_from("<8I", data, 0)
    expected_cpu, expected_subtype = {"arm64": (0x100000c, 0), "x86_64": (0x1000007, 3)}[isa]
    require((magic, cpu, subtype & 0xffffff, kind) == (0xfeedfacf, expected_cpu, expected_subtype, 2), f"{path}: invalid linked field-subtraction mapping")
    rows = [row.split() for row in subprocess.check_output([nm, "-n", path], text=True).splitlines()]
    sym = [row for row in rows if len(row) == 3 and row[1:] == [symbol_kind, symbol]]
    require(len(sym) == 1, f"{path}: invalid linked field-subtraction mapping")
    address = int(sym[0][0], 16)
    require(32 + byte_count <= len(data), f"{path}: truncated Mach-O load commands")
    cursor, covering = 32, []
    for _ in range(commands):
        command, width = struct.unpack_from("<II", data, cursor)
        require(width >= 8 and cursor + width <= 32 + byte_count, f"{path}: invalid linked field-subtraction mapping")
        if command == 0x19:
            require(width >= 72, f"{path}: truncated Mach-O segment")
            start, length, offset, file_size, maximum, initial = struct.unpack_from("<QQQQii", data, cursor + 24)
            require(file_size <= length and offset + file_size <= len(data)
                    and start + length <= 1 << 64, f"{path}: invalid Mach-O segment")
            if start < address + size and address < start + length:
                covering.append((start, file_size, offset, initial, maximum))
        cursor += width
    require(cursor == 32 + byte_count and len(covering) == 1, f"{path}: invalid linked field-subtraction mapping")
    start, file_size, offset, initial, maximum = covering[0]
    require(initial == maximum == 5 and start <= address and address + size <= start + file_size, f"{path}: invalid linked field-subtraction mapping")
    off = offset + address - start
    return address, data[off:off + size]


def symbol_bytes_pe(path, machine, size, nm, symbol, *, symbol_kind="t"):
    data = path.read_bytes()
    require(data.startswith(b"MZ"), f"{path}: invalid linked field-subtraction mapping")
    pe, = struct.unpack_from("<I", data, 0x3c)
    require(data[pe:pe+4] == b"PE\0\0", f"{path}: invalid linked field-subtraction mapping")
    cpu, sections, _, _, _, opt_size, flags = struct.unpack_from("<HHIIIHH", data, pe + 4)
    require(cpu == machine and flags & 0x2002 == 2, f"{path}: invalid linked field-subtraction mapping")
    opt = pe + 24
    require(struct.unpack_from("<H", data, opt)[0] == 0x20b, f"{path}: invalid linked field-subtraction mapping")
    base, = struct.unpack_from("<Q", data, opt + 24)
    records = [row.split() for row in subprocess.check_output([nm, "-n", path], text=True).splitlines()]
    sym = [row for row in records if len(row) == 3 and row[1:] == [symbol_kind, symbol]]
    require(len(sym) == 1, f"{path}: invalid linked field-subtraction mapping")
    va = int(sym[0][0], 16)
    rva = va - base
    mapped = []
    for i in range(sections):
        _, extent, start, raw_size, offset, reloc, _, nreloc, _, props = struct.unpack_from(
            "<8s6I2HI", data, opt + opt_size + 40 * i)
        require(reloc == nreloc == 0 and offset + raw_size <= len(data), f"{path}: invalid linked field-subtraction mapping")
        mapped.append((start, min(extent, raw_size), offset, props))

    def extract(start, length, rx=False):
        cover = [(a, w, b, p) for a, w, b, p in mapped if a < start + length and start < a + w]
        require(len(cover) == 1, f"{path}: invalid linked field-subtraction mapping")
        a, w, b, p = cover[0]
        require(a <= start and start + length <= a + w and (not rx or p & 0xe0000000 == 0x60000000), f"{path}: invalid linked field-subtraction mapping")
        return data[b+start-a:b+start-a+length]

    count, = struct.unpack_from("<I", data, opt + 108)
    require(count == 16 and opt_size >= 112 + 8 * count, f"{path}: invalid linked field-subtraction mapping")
    reloc_va, reloc_size = struct.unpack_from("<II", data, opt + 112 + 8 * 5)
    if reloc_size:
        reloc = extract(reloc_va, reloc_size)
        off = 0
        while off < len(reloc):
            page, width = struct.unpack_from("<II", reloc, off)
            require(width >= 8 and width % 2 == 0 and off + width <= len(reloc), f"{path}: invalid linked field-subtraction mapping")
            for i in range(off + 8, off + width, 2):
                patch, = struct.unpack_from("<H", reloc, i)
                if patch >> 12:
                    addr = page + (patch & 4095)
                    require(addr + 8 <= rva or rva + size <= addr, f"{path}: invalid linked field-subtraction mapping")
            off += width
    iat, iat_size = struct.unpack_from("<II", data, opt + 112 + 8 * 12)
    require(iat + iat_size <= rva or rva + size <= iat, f"{path}: invalid linked field-subtraction mapping")
    return va, extract(rva, size, rx=True)


def object_code(path, nm, objdump, symbol, size):
    listing = subprocess.check_output([nm, "-S", str(path)], text=True)
    names = [fields for row in listing.splitlines() if len(fields := row.split()) >= 3 and fields[-2:] in [["t", symbol], ["t", "_" + symbol]]]
    require(len(names) == 1, f"{path}: expected a unique archived {symbol} symbol")
    start = int(names[0][0], 16)
    section = "__text" if "macos-" in path.parent.name else ".text"
    dump = subprocess.check_output([objdump, "-s", "-j", section, str(path)], text=True)
    cells = {}
    for row in dump.splitlines():
        match = re.fullmatch(r" ([0-9a-f]+) ((?:[0-9a-f]{2,8} ?)+)  +.*", row)
        if match:
            offset = int(match[1], 16)
            for i, byte in enumerate(bytes.fromhex(match[2])):
                cells[offset+i] = byte
    relocs = subprocess.check_output([objdump, "-r", str(path)], text=True)
    active = False
    for row in relocs.splitlines():
        match = re.fullmatch(r"RELOCATION RECORDS FOR \[([\w.]+)\]:", row)
        if match:
            active = match[1] == section
            continue
        match = re.match(r"^([0-9a-f]+)\s", row)
        if active and match:
            offset = int(match[1], 16)
            require(not start <= offset < start + size,
                    f"{path}: archived {symbol} has a relocation at {offset:#x}")
    return bytes(cells[start+i] for i in range(size))

def recorded(source, namespace, size):
    declaration = rf"namespace {namespace}\s+def instructions : List \(Array UInt8\) := \[(.*?)^\]"
    match = re.search(declaration, source, re.M | re.S)
    require(match is not None, f"missing {namespace} field-subtraction image")
    result = bytes(int(value, 16) for value in re.findall(r"0x([0-9a-f]{2})\b", match[1]))
    require(len(result) == size, f"{namespace} field-subtraction image has the wrong size")
    return result


def check(build, nm="llvm-nm", root=ROOT, linker="ld64.lld", retain=None, objdump="llvm-objdump", members=None):
    selected = tuple(SYMBOLS) if members is None else tuple(members)
    require(selected and len(set(selected)) == len(selected) and all(m in SYMBOLS for m in selected),
            "invalid field-subtraction member selection")
    source = (root / IMAGE).read_text()
    sail_source = (root / SAIL_CALL).read_text()
    suffixes = {}
    for member in selected:
        matches = re.findall(rf"^  \| \.{member} => 0x([0-9a-f]{{4}})$", sail_source, re.M)
        require(len(matches) == 1, f"missing unique {member} compressed-return fetch suffix")
        suffixes[member] = int(matches[0], 16).to_bytes(2, "little")
    report = {}
    with TemporaryDirectory() as temporary:
        for isa, (namespace, size, elf_machine, pe_machine) in TARGETS.items():
            expected = recorded(source, namespace, size)
            supported = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for os_name in supported:
                target = f"{os_name}-{isa}"
                directory = build / target
                archive_path = directory / "libasm-crypto.a"
                archive = archive_path.read_bytes()
                binary = directory / ("runner.exe" if os_name == "windows" else "runner")
                if os_name == "macos" and not binary.is_file():
                    binary = Path(temporary) / target
                    static = [] if Path(linker).name == "ld64.lld" else ["-static"]
                    subprocess.run([linker, "-arch", isa, *static, "-platform_version", "macos", "12.0", "12.0",
                                    "-no_uuid", "-e", "_crypto_x25519", "-u", "_crypto_x25519",
                                    "-u", "_crypto_ed25519_public_key", "-o", binary, archive_path],
                                   check=True, capture_output=True)
                routines = {}
                for member in selected:
                    symbol, public = SYMBOLS[member]
                    object_path = directory / f"{member}.o"
                    obj = object_path.read_bytes()
                    require(archive_object(archive, object_path.name) == obj, f"{target}: archive member differs")
                    require(object_code(object_path, nm, objdump, symbol, size) == expected,
                            f"{target}: archived {symbol} instructions differ from Lean")
                    public = ("_" + public if os_name == "macos" else public).encode()
                    binding = archive_binding(os_name, archive, obj, public, member_name=object_path.name)
                    if os_name == "linux":
                        extended = {symbol: (size, size + 2)} if isa == "riscv64" else {}
                        address, code = read_images(binary, nm, elf_machine, 0, 0,
                                                   {symbol: (symbol, "t")}, extended=extended)[symbol]
                    elif os_name == "windows":
                        address, code = symbol_bytes_pe(binary, pe_machine, size, nm, symbol)
                    else:
                        address, code = symbol_bytes_macho(binary, isa, size, nm, symbol)
                    fetch_tail = 2 if isa == "riscv64" else 0
                    require(len(code) == size + fetch_tail and code[:size] == expected,
                            f"{target}: linked {symbol} instructions differ from Lean")
                    if isa == "riscv64":
                        require(code[size:] == suffixes[member],
                                f"{target}: linked {symbol} return fetch suffix differs from Lean")
                    routines[symbol] = {
                        "entry_address": address,
                        "archive_entry": binding,
                        "object_sha256": sha256(obj),
                        "instruction_sha256": sha256(code[:size]),
                        "fetch_suffix": code[size:].hex(),
                    }
                    if retain is not None:
                        destination = retain / target
                        destination.mkdir(parents=True, exist_ok=True)
                        shutil.copyfile(object_path, destination / object_path.name)
                require(len({routine["entry_address"] for routine in routines.values()}) == len(selected),
                        f"{target}: routine entries overlap")
                report[target] = {
                    "archive_sha256": sha256(archive),
                    "linked_artifact_sha256": sha256(binary.read_bytes()),
                    "routines": routines,
                }
                if retain is not None:
                    shutil.copyfile(binary, destination / "linked-image")
                    shutil.copyfile(archive_path, destination / archive_path.name)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--linker", default="ld64.lld")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--retain", type=Path)
    parser.add_argument("--member", choices=tuple(SYMBOLS), action="append")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, linker=args.linker, retain=args.retain, objdump=args.objdump, members=args.member), indent=2, sort_keys=True))
