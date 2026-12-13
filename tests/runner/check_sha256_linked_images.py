#!/usr/bin/env python3
"""Check the seven scalar and six SHA-accelerated linked SHA-256 entry images."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_sha256"
MACHINES = {"arm64": 183, "x86_64": 62, "riscv64": 243}
PE_MACHINES = {"arm64": 0xAA64, "x86_64": 0x8664}
MODELS = {
    ("arm64", ""): ("ARM64SHA256Image", 4, 0x25C, 0x260),
    ("arm64", "-sha"): ("ARM64SHA256SHAImage", 4, 0x294, 0x2A0),
    ("x86_64", ""): ("X86SHA256Image", 1, 0x385, 0x390),
    ("x86_64", "-sha"): ("X86SHA256SHAImage", 1, 0x3C7, 0x3E0),
    ("riscv64", ""): ("RISCV64SHA256Image", 1, 0x416, 0x420),
}


def expected_model(isa, variant, root):
    name, unit, end, constants = MODELS[isa, variant]
    source = root / "lean" / "Models" / (name + ".lean")
    match = re.search(r"def image(?:Words)? : [^\n]+ := #\[(.*?)\n\]", source.read_text(), re.S)
    require(match is not None, f"{source}: missing SHA-256 image")
    words = match[1].split(",")
    pattern = r"\s*0x[0-9a-f]+" + (r"(?:#32)?" if unit == 4 else "") + r"\s*"
    require(all(re.fullmatch(pattern, word) for word in words),
            f"{source}: unexpected image encoding")
    image = b"".join(int(word.split("#", 1)[0], 16).to_bytes(unit, "little") for word in words)
    require(0 < end <= constants and len(image) == constants + 288,
            f"{source}: unexpected image extent")
    return image, end, constants


def linux_image(binary, isa, length, end, nm):
    data = binary.read_bytes()
    require(data.startswith(b"\x7fELF\x02\x01\x01"),
            f"{binary}: expected little-endian ELF64")
    kind, machine = struct.unpack_from("<HH", data, 16)
    require((kind, machine) == (2, MACHINES[isa]), f"{binary}: wrong ELF type or ISA")
    phoff, = struct.unpack_from("<Q", data, 32)
    phsize, phcount = struct.unpack_from("<HH", data, 54)
    require(phsize == 56 and phoff + phsize * phcount <= len(data),
            f"{binary}: invalid ELF program header table")

    records = subprocess.check_output([nm, "-n", "-S", binary], text=True).splitlines()
    rows = [row.split() for row in records if row.split()[-2:] == ["T", ENTRY]]
    require(len(rows) == 1 and len(rows[0]) == 4, f"{binary}: expected one {ENTRY} symbol")
    address, extent = (int(field, 16) for field in rows[0][:2])
    require(extent == end, f"{binary}: wrong SHA-256 code symbol extent")
    mappings = []
    for index in range(phcount):
        kind, flags, off, va, _, file_size, mem_size, align = struct.unpack_from(
            "<IIQQQQQQ", data, phoff + phsize * index)
        require(kind not in (2, 3), f"{binary}: dynamic ELF loading")
        if kind != 1:
            continue
        require(0 < align and align & (align - 1) == 0 and va % align == off % align,
                f"{binary}: inconsistent load alignment")
        require(file_size <= mem_size and off + file_size <= len(data) and va + mem_size <= 1 << 64,
                f"{binary}: invalid ELF load bounds")
        if mem_size and va < address + length and address < va + mem_size:
            mappings.append((flags, off, va, file_size))
    require(len(mappings) == 1, f"{binary}: ambiguous SHA-256 mapping")
    flags, off, va, file_size = mappings[0]
    require(flags == 5 and va <= address and address + length <= va + file_size,
            f"{binary}: SHA-256 image requires file-backed RX memory")
    start = off + address - va
    return address, data[start:start + length]


def require_no_macho_bindings(binary):
    data = binary.read_bytes()
    commands, width = struct.unpack_from("<II", data, 16)
    offset = 32
    require(offset + width <= len(data), f"{binary}: truncated Mach-O load commands")
    for _ in range(commands):
        cmd, size = struct.unpack_from("<II", data, offset)
        require(size >= 8 and offset + size <= 32 + width, f"{binary}: malformed Mach-O load command")
        if cmd in (0x22, 0x80000022):
            require(size == 48 and not any(struct.unpack_from("<8I", data, offset + 8)),
                    f"{binary}: Mach-O rebasing or binding")
        require(cmd != 0x80000034, f"{binary}: Mach-O chained fixups")
        offset += size
    require(offset == width + 32, f"{binary}: inconsistent Mach-O command size")


def check_target(directory, binary, os_name, isa, variant, root, nm):
    model, end, constants = expected_model(isa, variant, root)
    symbol = "_" + ENTRY if os_name == "macos" else ENTRY
    if os_name == "linux":
        address, actual = linux_image(binary, isa, len(model), end, nm)
    elif os_name == "macos":
        address, actual = symbol_bytes_macho(binary, isa, len(model), nm, symbol, symbol_kind="T")
        require_no_macho_bindings(binary)
    else:
        address, actual = symbol_bytes_pe(binary, PE_MACHINES[isa], len(model), nm, symbol, symbol_kind="T")
    require(address % 16 == 0 and address + len(model) <= 1 << 64,
            f"{binary}: invalid SHA-256 image address")
    require(actual == model, f"{binary}: SHA-256 instructions or constants differ from Lean")

    member_name = "sha256x.o" if variant else "sha256.o"
    archive = (directory / f"libasm-crypto{variant}.a").read_bytes()
    member = (directory / member_name).read_bytes()
    binding = archive_binding(os_name, archive, member, symbol.encode(), member_name)
    return {
        "archive_sha256": sha256(archive).hexdigest(),
        "linked_artifact_sha256": sha256(binary.read_bytes()).hexdigest(),
        "routines": {ENTRY: {
            "entry_address": address,
            "instruction_sha256": sha256(actual[:end]).hexdigest(),
            "image_sha256": sha256(actual).hexdigest(),
            "archive_entry": binding,
            "object_sha256": sha256(member).hexdigest(),
            "constants_offset": constants,
            "constants_sha256": sha256(actual[constants:]).hexdigest(),
        }},
    }


def check(build, root=ROOT, *, nm="llvm-nm", linker="ld64.lld"):
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in MACHINES:
            systems = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            for os_name in systems:
                for variant in ("", "-sha") if isa != "riscv64" else ("",):
                    target = f"{os_name}-{isa}"
                    directory = build / target
                    binary = directory / f"runner{variant}"
                    if os_name == "windows":
                        binary = binary.with_suffix(".exe")
                    if os_name == "macos":
                        binary = Path(scratch) / (target + variant)
                        archive = directory / f"libasm-crypto{variant}.a"
                        symbol = "_" + ENTRY
                        subprocess.run([linker, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                                    "-no_uuid", "-e", symbol, "-u", symbol, "-o", binary, archive],
                                    check=True, capture_output=True)
                    report[target + variant] = check_target(
                        directory, binary, os_name, isa, variant, root, nm)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.root), indent=2, sort_keys=True))
