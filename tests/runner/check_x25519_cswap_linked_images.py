#!/usr/bin/env python3
"""Bind the conditional-swap leaf to each target's linked image and archive."""

import argparse
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
from check_hmac_linked_images import read_images
from check_keccak_linked_images import sha256
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/X25519CswapImage.lean"
SYMBOL = "crypto_x25519_cswap"
TABLE = {"cswap": (SYMBOL, "t")}
TARGETS = {
    "arm64": ("ARM64", 100, 183, 0xaa64),
    "x86_64": ("X86_64", 121, 62, 0x8664),
    "riscv64": ("RISCV64", 130, 243, None),
}


def symbol_bytes_macho(path, isa, size, nm):
    data = path.read_bytes()
    magic, cpu, subtype, kind, commands, byte_count, _, _ = struct.unpack_from("<8I", data, 0)
    expected_cpu, expected_subtype = {"arm64": (0x100000c, 0), "x86_64": (0x1000007, 3)}[isa]
    require((magic, cpu, subtype & 0xffffff, kind) == (0xfeedfacf, expected_cpu, expected_subtype, 2), f"{path}: invalid linked CSwap mapping")
    rows = [row.split() for row in subprocess.check_output([nm, "-n", path], text=True).splitlines()]
    sym = [row for row in rows if len(row) == 3 and row[1:] == ["t", SYMBOL]]
    require(len(sym) == 1, f"{path}: invalid linked CSwap mapping")
    address = int(sym[0][0], 16)
    require(32 + byte_count <= len(data), f"{path}: truncated Mach-O load commands")
    cursor, covering = 32, []
    for _ in range(commands):
        command, width = struct.unpack_from("<II", data, cursor)
        require(width >= 8 and cursor + width <= 32 + byte_count, f"{path}: invalid linked CSwap mapping")
        if command == 0x19:
            require(width >= 72, f"{path}: truncated Mach-O segment")
            start, length, offset, file_size, maximum, initial = struct.unpack_from("<QQQQii", data, cursor + 24)
            require(file_size <= length and offset + file_size <= len(data)
                    and start + length <= 1 << 64, f"{path}: invalid Mach-O segment")
            if start < address + size and address < start + length:
                covering.append((start, file_size, offset, initial, maximum))
        cursor += width
    require(cursor == 32 + byte_count and len(covering) == 1, f"{path}: invalid linked CSwap mapping")
    start, file_size, offset, initial, maximum = covering[0]
    require(initial == maximum == 5 and start <= address and address + size <= start + file_size, f"{path}: invalid linked CSwap mapping")
    off = offset + address - start
    return address, data[off:off + size]


def symbol_bytes_pe(path, machine, size, nm):
    data = path.read_bytes()
    require(data.startswith(b"MZ"), f"{path}: invalid linked CSwap mapping")
    pe, = struct.unpack_from("<I", data, 0x3c)
    require(data[pe:pe+4] == b"PE\0\0", f"{path}: invalid linked CSwap mapping")
    cpu, sections, _, _, _, opt_size, flags = struct.unpack_from("<HHIIIHH", data, pe + 4)
    require(cpu == machine and flags & 0x2002 == 2, f"{path}: invalid linked CSwap mapping")
    opt = pe + 24
    require(struct.unpack_from("<H", data, opt)[0] == 0x20b, f"{path}: invalid linked CSwap mapping")
    base, = struct.unpack_from("<Q", data, opt + 24)
    records = [row.split() for row in subprocess.check_output([nm, "-n", path], text=True).splitlines()]
    sym = [row for row in records if len(row) == 3 and row[1:] == ["t", SYMBOL]]
    require(len(sym) == 1, f"{path}: invalid linked CSwap mapping")
    va = int(sym[0][0], 16)
    rva = va - base
    mapped = []
    for i in range(sections):
        _, extent, start, raw_size, offset, reloc, _, nreloc, _, props = struct.unpack_from(
            "<8s6I2HI", data, opt + opt_size + 40 * i)
        require(reloc == nreloc == 0 and offset + raw_size <= len(data), f"{path}: invalid linked CSwap mapping")
        mapped.append((start, min(extent, raw_size), offset, props))

    def extract(start, length, rx=False):
        cover = [(a, w, b, p) for a, w, b, p in mapped if a < start + length and start < a + w]
        require(len(cover) == 1, f"{path}: invalid linked CSwap mapping")
        a, w, b, p = cover[0]
        require(a <= start and start + length <= a + w and (not rx or p & 0xe0000000 == 0x60000000), f"{path}: invalid linked CSwap mapping")
        return data[b+start-a:b+start-a+length]

    count, = struct.unpack_from("<I", data, opt + 108)
    require(count == 16 and opt_size >= 112 + 8 * count, f"{path}: invalid linked CSwap mapping")
    reloc_va, reloc_size = struct.unpack_from("<II", data, opt + 112 + 8 * 5)
    if reloc_size:
        reloc = extract(reloc_va, reloc_size)
        off = 0
        while off < len(reloc):
            page, width = struct.unpack_from("<II", reloc, off)
            require(width >= 8 and width % 2 == 0 and off + width <= len(reloc), f"{path}: invalid linked CSwap mapping")
            for i in range(off + 8, off + width, 2):
                patch, = struct.unpack_from("<H", reloc, i)
                if patch >> 12:
                    addr = page + (patch & 4095)
                    require(addr + 8 <= rva or rva + size <= addr, f"{path}: invalid linked CSwap mapping")
            off += width
    iat, iat_size = struct.unpack_from("<II", data, opt + 112 + 8 * 12)
    require(iat + iat_size <= rva or rva + size <= iat, f"{path}: invalid linked CSwap mapping")
    return va, extract(rva, size, rx=True)


def recorded(source, namespace, size):
    declaration = rf"namespace {namespace}\s+def instructions : List \(Array UInt8\) := \[(.*?)^\]"
    match = re.search(declaration, source, re.M | re.S)
    require(match is not None, f"missing {namespace} CSwap image")
    result = bytes(int(value, 16) for value in re.findall(r"0x([0-9a-f]{2})\b", match[1]))
    require(len(result) == size, f"{namespace} CSwap image has the wrong size")
    return result


def check(build, nm="llvm-nm", root=ROOT, linker="ld64.lld", retain=None):
    source = (root / IMAGE).read_text()
    report = {}
    with TemporaryDirectory() as temporary:
        for isa, (namespace, size, elf_machine, pe_machine) in TARGETS.items():
            expected = recorded(source, namespace, size)
            supported = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for os_name in supported:
                target = f"{os_name}-{isa}"
                directory = build / target
                object_path = directory / "x25519.o"
                archive_path = directory / "libasm-crypto.a"
                archive, obj = archive_path.read_bytes(), object_path.read_bytes()
                require(archive_object(archive, "x25519.o") == obj, f"{target}: archive member differs")
                public = b"_crypto_x25519" if os_name == "macos" else b"crypto_x25519"
                binding = archive_binding(os_name, archive, obj, public, member_name="x25519.o")
                if os_name == "linux":
                    binary = directory / "runner"
                    # The compressed RET is fetched through a four-byte Sail word.
                    extended = {"cswap": (size, size + 2)} if isa == "riscv64" else {}
                    address, code = read_images(binary, nm, elf_machine, 0, 0, TABLE, extended=extended)["cswap"]
                elif os_name == "windows":
                    binary = directory / "runner.exe"
                    address, code = symbol_bytes_pe(binary, pe_machine, size, nm)
                else:
                    # The build artifact contains the Darwin archives. Link a
                    # deterministic probe through the archive symbol directory.
                    binary = Path(temporary) / target
                    subprocess.run([linker, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                                    "-no_uuid", "-e", "_crypto_x25519", "-u", "_crypto_x25519",
                                    "-o", binary, archive_path],
                                   check=True, capture_output=True)
                    address, code = symbol_bytes_macho(binary, isa, size, nm)
                fetch_tail = 2 if isa == "riscv64" else 0
                require(len(code) == size + fetch_tail and code[:size] == expected,
                        f"{target}: linked CSwap instructions differ from Lean")
                report[target] = {
                    "entry_address": address,
                    "archive_entry": binding,
                    "archive_sha256": sha256(archive),
                    "object_sha256": sha256(obj),
                    "linked_artifact_sha256": sha256(binary.read_bytes()),
                    "instruction_sha256": sha256(code[:size]),
                    "fetch_suffix_sha256": sha256(code[size:]),
                }
                if retain is not None:
                    destination = retain / target
                    destination.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(binary, destination / "linked-image")
                    shutil.copyfile(archive_path, destination / archive_path.name)
                    shutil.copyfile(object_path, destination / object_path.name)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--linker", default="ld64.lld")
    parser.add_argument("--retain", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, linker=args.linker, retain=args.retain), indent=2, sort_keys=True))
