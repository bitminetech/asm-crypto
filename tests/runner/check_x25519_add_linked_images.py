#!/usr/bin/env python3
"""Bind a local Curve25519 field addition symbol to the checked native image."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_aes128_ctr_linked_images import object_text
from check_arm64_artifacts import archive_object, require
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/X25519AddImage.lean"
LEAF = "crypto_x25519_add"
EXPORT = "crypto_x25519"
MEMBER = "x25519.o"
LAYOUT = {
    "arm64": ("arm64Instructions", 183, 84),
    "x86_64": ("x86Instructions", 62, 76),
    "riscv64": ("riscvInstructions", 243, 168),
}


def symbol(path, nm, *, leaf=LEAF, elf=False):
    flags = ["-S", "-n"] if elf else ["-n"]
    found = []
    for row in subprocess.check_output([nm, *flags, path], text=True).splitlines():
        fields = row.split()
        if len(fields) == (4 if elf else 3) and fields[-1].removeprefix("_") == leaf:
            require(fields[-2] == "t", f"{path}: {leaf} must be a local code symbol")
            found.append((int(fields[0], 16), int(fields[1], 16) if elf else None))
    require(len(found) == 1, f"{path}: expected one {leaf} symbol")
    return found[0]


def loaded_code(path, machine, size, nm, *, leaf=LEAF, suffix=b""):
    entry, width = symbol(path, nm, leaf=leaf, elf=True)
    data = path.read_bytes()
    require(data[:6] == b"\x7fELF\x02\x01", f"{path}: expected little-endian ELF64")
    header = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    require(header[1] == machine and header[8] == 56 and width == size,
            f"{path}: ELF machine, program header, or function width differs")
    span = width + len(suffix)
    segments = []
    for i in range(header[9]):
        offset = header[4] + i * header[8]
        kind, flags, file_offset, address, _, filesz, _, _ = struct.unpack_from("<IIQQQQQQ", data, offset)
        if kind == 1 and flags & 1 and address <= entry and entry + span <= address + filesz:
            start = file_offset + entry - address
            require(start + span <= len(data), f"{path}: load region exceeds file size")
            segments.append(data[start:start + span])
    require(len(segments) == 1, f"{path}: expected a unique executable load region")
    require(segments[0][width:] == suffix, f"{path}: fetch suffix differs from Lean")
    return entry, segments[0][:width]



def macho_code(path, isa, size, nm, *, leaf):
    address, _ = symbol(path, nm, leaf=leaf)
    return address, macho_code_at(path, isa, address, size, leaf=leaf)


def macho_code_at(path, isa, address, size, *, leaf):
    data = path.read_bytes()
    magic, cpu, subtype, kind, count, command_size, _, _ = struct.unpack_from("<8I", data)
    expected_cpu = {"arm64": (0x100000c, (0,)), "x86_64": (0x1000007, (3, 0x80000003))}
    cpu_type, subtypes = expected_cpu[isa]
    require(magic == 0xfeedfacf and cpu == cpu_type and subtype in subtypes and kind == 2,
            f"{path}: expected a {isa} Mach-O executable")
    require(32 + command_size <= len(data), f"{path}: load commands exceed file size")
    cursor = 32
    mappings = []
    for _ in range(count):
        require(cursor + 8 <= 32 + command_size, f"{path}: truncated load command")
        command, width = struct.unpack_from("<II", data, cursor)
        require(width >= 8 and cursor + width <= 32 + command_size, f"{path}: invalid load command")
        if command == 0x19:
            require(width >= 72, f"{path}: truncated Mach-O segment command")
            start, extent, file_off, file_size, maximum, initial, sections = struct.unpack_from(
                "<QQQQiiI", data, cursor + 24)
            require(file_size <= extent and file_off + file_size <= len(data) and
                    start + extent <= 1 << 64 and width == 72 + 80 * sections,
                    f"{path}: invalid Mach-O segment")
            if start < address + size and address < start + extent:
                require(initial == maximum == 5 and start <= address
                        and address + size <= start + file_size, f"{path}: invalid executable mapping")
                ranges = []
                for i in range(sections):
                    section = cursor + 72 + 80 * i
                    name, segment, section_va, section_size, offset, _, reloc, nreloc, flags = (
                        struct.unpack_from("<16s16sQQIIIII", data, section))
                    if section_va <= address and address + size <= section_va + section_size:
                        require(name.rstrip(b"\0") == b"__text" and segment.rstrip(b"\0") == b"__TEXT"
                                and flags & 0x80000400 and reloc == nreloc == 0,
                                f"{path}: {leaf} is outside instruction bytes")
                        ranges.append(offset + address - section_va)
                require(ranges == [file_off + address - start], f"{path}: inconsistent text mapping")
                mappings.extend(ranges)
        cursor += width
    require(cursor == 32 + command_size and len(mappings) == 1,
            f"{path}: expected a unique executable section for {leaf}")
    return data[mappings[0]:mappings[0] + size]


def pe_code(path, isa, size, nm, *, leaf):
    address, _ = symbol(path, nm, leaf=leaf)
    return address, pe_code_at(path, isa, address, size, leaf=leaf)


def pe_code_at(path, isa, address, size, *, leaf):
    data = path.read_bytes()
    require(data[:2] == b"MZ", f"{path}: missing PE DOS signature")
    pe, = struct.unpack_from("<I", data, 0x3c)
    require(data[pe:pe + 4] == b"PE\0\0", f"{path}: missing PE signature")
    machine, sections, _, _, _, optional_size, flags = struct.unpack_from("<HHIIIHH", data, pe + 4)
    cpu = {"arm64": 0xaa64, "x86_64": 0x8664}
    require(machine == cpu[isa] and flags & 0x2002 == 2, f"{path}: expected a {isa} PE executable")
    opt = pe + 24
    require(optional_size >= 112 + 8 * 16 and struct.unpack_from("<H", data, opt)[0] == 0x20b,
            f"{path}: invalid PE32+ optional header")
    require(struct.unpack_from("<I", data, opt + 108)[0] == 16, f"{path}: invalid PE directory count")
    base, = struct.unpack_from("<Q", data, opt + 24)
    rva = address - base
    require(0 <= rva < 1 << 32, f"{path}: invalid {leaf} address")
    table = opt + optional_size
    require(table + 40 * sections <= len(data), f"{path}: truncated PE section table")
    mapped = []
    for i in range(sections):
        _, extent, start, raw_size, offset, reloc, _, nreloc, _, props = (
            struct.unpack_from("<8s6I2HI", data, table + 40 * i))
        require(reloc == nreloc == 0 and offset + raw_size <= len(data), f"{path}: invalid PE section")
        mapped.append((start, min(extent, raw_size), offset, props))

    def extract(start, length, executable=False):
        cover = [(a, w, b, p) for a, w, b, p in mapped if a < start + length and start < a + w]
        require(len(cover) == 1, f"{path}: expected a unique PE file mapping")
        a, w, b, p = cover[0]
        require(a <= start and start + length <= a + w and
                (not executable or p & 0xe0000020 == 0x60000020), f"{path}: invalid PE mapping")
        return data[b + start - a:b + start - a + length]

    reloc_va, reloc_size = struct.unpack_from("<II", data, opt + 112 + 8 * 5)
    if reloc_size:
        reloc = extract(reloc_va, reloc_size)
        cursor = 0
        while cursor < len(reloc):
            require(cursor + 8 <= len(reloc), f"{path}: truncated PE relocation block")
            page, width = struct.unpack_from("<II", reloc, cursor)
            require(width >= 8 and width % 2 == 0 and cursor + width <= len(reloc),
                    f"{path}: invalid PE relocation block")
            for i in range(cursor + 8, cursor + width, 2):
                patch, = struct.unpack_from("<H", reloc, i)
                if patch >> 12:
                    target = page + (patch & 4095)
                    require(target + 8 <= rva or rva + size <= target, f"{path}: relocated {leaf}")
            cursor += width
    iat, iat_size = struct.unpack_from("<II", data, opt + 112 + 8 * 12)
    require(iat_size == 0 or iat + iat_size <= rva or rva + size <= iat,
            f"{path}: import table overlaps {leaf}")
    return extract(rva, size, executable=True)


def object_code(path, os_name, size, nm, objdump, *, leaf=LEAF):
    entry, _ = symbol(path, nm, leaf=leaf)
    section = "__text" if os_name == "macos" else ".text"
    code = object_text(objdump, path, section)
    require(entry + size <= len(code), f"{path}: {leaf} exceeds the text section")
    in_text = False
    for row in subprocess.check_output([objdump, "-r", path], text=True).splitlines():
        header = re.fullmatch(r"RELOCATION RECORDS FOR \[([\w.]+)\]:", row)
        if header:
            in_text = header[1] == section
        elif in_text and row and not row.startswith("OFFSET"):
            match = re.fullmatch(r"([0-9a-f]+)\s+(\w+)\s+(\S+)", row)
            require(match is not None, f"{path}: unrecognized text relocation")
            offset = int(match[1], 16)
            width = 8
            if match[2] == "R_RISCV_ALIGN":
                alignment = re.fullmatch(r"\*ABS\*\+0x([0-9a-f]+)", match[3])
                require(alignment is not None, f"{path}: invalid RV64 alignment padding")
                width = int(alignment[1], 16)
                require(width in (2, 6, 14), f"{path}: unexpected RV64 alignment padding")
            require(offset + width <= entry or offset >= entry + size, f"{path}: relocated {leaf} code")
    return entry, bytes(code[entry:entry + size])


def model_code(source, declaration, size):
    if "." in declaration:
        namespace, declaration = declaration.split(".", 1)
        parts = source.split(f"namespace {namespace}\n")
        require(len(parts) == 2, f"missing or ambiguous Lean namespace {namespace}")
        sections = parts[1].split(f"end {namespace}\n")
        require(len(sections) == 2, f"missing or ambiguous Lean namespace end {namespace}")
        source = sections[0] + f"end {namespace}\n"
    match = re.search(rf"^def {declaration} : List \(Array UInt8\) := (.*?)(?=^def |^end )", source, re.M | re.S)
    require(match is not None, f"missing Lean image {declaration}")
    code = bytes(int(v, 16) for v in re.findall(r"0x([0-9a-f]{2})\b", match[1]))
    require(len(code) == size, f"Lean image {declaration} has an incorrect width")
    return code


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def check(build, nm="llvm-nm", root=ROOT, objdump="llvm-objdump", linker="ld.lld", *,
          member=MEMBER, exported_name=EXPORT, leaf=LEAF,
          macho_linker="ld64.lld", pe_linker="lld-link", image=IMAGE, layout=LAYOUT,
          variants=False, riscv_suffix=b""):
    source = (root / image).read_text()
    receipt = {}
    with TemporaryDirectory() as scratch:
        for isa, (name, machine, size) in layout.items():
            expected = model_code(source, name, size)
            platform_names = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for os_name in platform_names:
                directory = build / f"{os_name}-{isa}"
                obj = directory / member
                suffix = riscv_suffix if isa == "riscv64" else b""
                for variant in ("", "-sha") if variants and isa != "riscv64" else ("",):
                    profile = directory.name + variant
                    archive_path = directory / f"libasm-crypto{variant}.a"
                    archive = archive_path.read_bytes()
                    obj_bytes = obj.read_bytes()
                    require(variant or archive_object(archive, member) == obj_bytes, f"{directory}: archive member differs")
                    exported = (("_" if os_name == "macos" else "") + exported_name).encode()
                    binding = archive_binding(os_name, archive, obj_bytes, exported, member)
                    local_entry, actual = object_code(obj, os_name, size, nm, objdump, leaf=leaf)
                    require(actual == expected, f"{directory}: object bytes differ from Lean")
                    extra = {}
                    if os_name == "linux":
                        runner = directory / f"runner{variant}"
                        start, linked = loaded_code(runner, machine, size, nm, leaf=leaf, suffix=suffix)
                        require(linked == expected, f"{directory}: linked runner bytes differ from Lean")
                        relinked = Path(scratch) / profile
                        subprocess.run([linker, f"--entry={exported_name}", "-Ttext=0x220000", obj, archive_path, "-o", relinked],
                                       check=True, capture_output=True)
                        relinked_entry, probe_code = loaded_code(relinked, machine, size, nm, leaf=leaf, suffix=suffix)
                        require(probe_code == expected, f"{profile}: isolated relink differs from Lean")
                        if variants and isa == "riscv64":
                            require(start % 8 == relinked_entry % 8 == 0,
                                    f"{profile}: RV64 proof entry is not eight-byte aligned")
                        extra = {"runner_entry": start, "runner_sha256": sha256(runner.read_bytes())}
                        if variants:
                            extra.update(relink_entry=relinked_entry, relink_sha256=sha256(relinked.read_bytes()),
                                         fetch_suffix=suffix.hex())
                    else:
                        relinked = Path(scratch) / profile
                        if os_name == "windows":
                            runner = directory / f"runner{variant}.exe"
                            start, linked = pe_code(runner, isa, size, nm, leaf=leaf)
                            require(linked == expected, f"{directory}: linked runner bytes differ from Lean")
                            extra = {"runner_entry": start, "runner_sha256": sha256(runner.read_bytes())}
                            cpu = {"arm64": "arm64", "x86_64": "x64"}[isa]
                            command = [pe_linker, f"/machine:{cpu}", f"/entry:{exported_name}",
                                       "/subsystem:console", "/nodefaultlib", "/timestamp:0", "/debug:dwarf",
                                       f"/out:{relinked}", archive_path]
                            reader = pe_code
                        else:
                            exported_name_macho = "_" + exported_name
                            command = [macho_linker, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                                       "-no_uuid", "-e", exported_name_macho, "-u", exported_name_macho,
                                       "-o", relinked, archive_path]
                            reader = macho_code
                        subprocess.run(command, check=True, capture_output=True)
                        relinked_entry, linked = reader(relinked, isa, size, nm, leaf=leaf)
                        require(linked == expected, f"{directory}: isolated relink differs from Lean")
                        extra.update(relink_entry=relinked_entry, relink_sha256=sha256(relinked.read_bytes()))
                    receipt[profile] = {
                        **extra, "archive_entry": binding, "local_entry": local_entry,
                        "local_code_sha256": sha256(actual), "archive_sha256": sha256(archive),
                        "object_sha256": sha256(obj_bytes),
                    }
    return receipt


def check_standard(build, nm="llvm-nm", root=ROOT):
    # X25519 and Ed25519 use the same p = 2^255 - 19 addition.
    # The production X25519 symbol is extracted separately in every image.
    return check(build, nm, root, image="lean/Models/Ed25519AddImage.lean", layout={
        "arm64": ("ARM64.instructions", 183, 84),
        "x86_64": ("X86_64.instructions", 62, 76),
        "riscv64": ("RISCV64.instructions", 243, 168),
    }, variants=True, riscv_suffix=b"\x13\x00")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check_standard(args.build), indent=2))
