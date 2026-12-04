#!/usr/bin/env python3
"""Bind the SHA-512 init instructions and IV to each supported built artifact."""

import argparse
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
from check_keccak_linked_images import sha256
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/SHA512InitImage.lean"
ENTRY = "crypto_sha512_init"
TARGETS = {
    "arm64": ("ARM64", 183, 48, 0x820),
    "riscv64": ("RISCV64", 243, 80, 0xae0),
    "x86_64": ("X86", 62, 83, 0x940),
}


def symbol(path, wanted, nm, *, elf=False):
    flags = ["-S", "-n"] if elf else ["-n"]
    found = []
    for row in subprocess.check_output([nm, *flags, path], text=True).splitlines():
        parts = row.split()
        if len(parts) == (4 if elf else 3) and parts[-1].removeprefix("_") == wanted:
            require(parts[-2] == ("T" if wanted == ENTRY else "t"), f"{path}: unexpected {wanted} binding")
            found.append((int(parts[0], 16), int(parts[1], 16) if elf else None))
    require(len(found) == 1, f"{path}: expected one {wanted} symbol")
    return found[0]


def loaded(raw, header, address, size):
    segments = []
    for i in range(header[9]):
        pos = header[4] + i * header[8]
        kind, flags, offset, vaddr, _, filesz, _, _ = struct.unpack_from("<IIQQQQQQ", raw, pos)
        if kind == 1 and flags & 1 and vaddr <= address and address + size <= vaddr + filesz:
            start = offset + address - vaddr
            require(start + size <= len(raw), "ELF executable range exceeds file size")
            segments.append(raw[start:start + size])
    require(len(segments) == 1, f"expected one executable segment at {address:#x}")
    return segments[0]


def elf_image(path, isa, nm):
    _, machine, size, iv_offset = TARGETS[isa]
    raw = path.read_bytes()
    require(raw[:6] == b"\x7fELF\x02\x01", f"{path}: expected little-endian ELF64")
    header = struct.unpack_from("<HHIQQQIHHHHHH", raw, 16)
    require(header[1] == machine and header[8] == 56, f"{path}: different ELF machine or header width")
    start, span = symbol(path, ENTRY, nm, elf=True)
    require(size == span, f"{path}: SHA-512 init size differs")
    return start, (loaded(raw, header, start, size), loaded(raw, header, start + iv_offset, 64))


def native_image(path, os_name, isa, nm, objdump):
    _, _, size, iv_offset = TARGETS[isa]
    section = "__text" if os_name == "macos" else ".text"
    text = object_text(objdump, path, section)
    start, _ = symbol(path, ENTRY, nm)
    iv = start + iv_offset
    ranges = [(start, start + size), (iv, iv + 64)]
    require(iv + 64 <= len(text), f"{path}: SHA-512 init literal table exceeds text segment")
    active = False
    applied = set()
    for row in subprocess.check_output([objdump, "-r", path], text=True).splitlines():
        header = re.fullmatch(r"RELOCATION RECORDS FOR \[([\w.]+)\]:", row)
        if header:
            active = header[1] == section
            continue
        if not active or not row or row.startswith("OFFSET"):
            continue
        fields = re.fullmatch(r"([0-9a-f]+)\s+(\w+)\s+(\S+)", row)
        require(fields is not None, f"{path}: malformed text relocation {row!r}")
        offset, kind, target = int(fields[1], 16), fields[2], fields[3]
        if not any(offset < end and offset + 8 > begin for begin, end in ranges):
            continue
        require((os_name, isa, offset, kind, target) ==
                ("macos", "x86_64", start + 3, "X86_64_RELOC_SIGNED", "crypto_sha512_blocks"),
                f"{path}: unsupported SHA-512 init relocation {row!r}")
        require(offset not in applied, f"{path}: duplicate SHA-512 init relocation")
        applied.add(offset)
        addend, = struct.unpack_from("<i", text, offset)
        anchor, _ = symbol(path, target, nm)
        require(anchor + addend == iv, f"{path}: SHA-512 init relocation does not address IV")
        struct.pack_into("<i", text, offset, anchor + addend - offset - 4)
    return start, (bytes(text[start:start + size]), bytes(text[iv:iv + 64]))


def recorded(source, name, kind):
    declaration = r"List \(Array UInt8\)" if kind == "Code" else r"Array UInt8"
    match = re.search(rf"^def {name}{kind} : {declaration} := (.*?)(?=^def |^end )", source, re.M | re.S)
    require(match is not None, f"missing recorded {name} {kind}")
    return bytes(int(value, 16) for value in re.findall(r"0x([0-9a-f]{2})\b", match[1]))


def check(build, nm="llvm-nm", root=ROOT, objdump="llvm-objdump", linker="ld.lld"):
    source = (root / IMAGE).read_text()
    report = {}
    with TemporaryDirectory() as temporary:
        for isa, (name, _, size, _) in TARGETS.items():
            expected = (recorded(source, name, "Code"), recorded(source, name, "IV"))
            require(tuple(map(len, expected)) == (size, 64), f"{isa}: recorded init image has wrong width")
            supported = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            for os_name in supported:
                target = f"{os_name}-{isa}"
                directory = build / target
                obj = directory / "sha512.o"
                archive = (directory / "libasm-crypto.a").read_bytes()
                obj_bytes = obj.read_bytes()
                require(archive_object(archive, "sha512.o") == obj_bytes, f"{target}: SHA-512 archive member differs")
                entry = (("_" if os_name == "macos" else "") + ENTRY).encode()
                binding = archive_binding(os_name, archive, obj_bytes, entry, "sha512.o")
                extra = {}
                if os_name == "linux":
                    runner = directory / "runner"
                    start, actual = elf_image(runner, isa, nm)
                    image = Path(temporary) / isa
                    subprocess.run([linker, f"--entry={ENTRY}", "-Ttext=0x220000", obj, "-o", image],
                                   check=True, capture_output=True)
                    _, relinked = elf_image(image, isa, nm)
                    require(relinked == expected, f"{target}: isolated relink differs from Lean")
                    extra["runner_sha256"] = sha256(runner.read_bytes())
                else:
                    start, actual = native_image(obj, os_name, isa, nm, objdump)
                require(actual == expected, f"{target}: SHA-512 init instructions or IV differ from Lean")
                report[target] = {
                    **extra, "entry_address": start, "archive_entry": binding,
                    "archive_sha256": sha256(archive), "object_sha256": sha256(obj_bytes),
                    "init_sha256": sha256(actual[0]), "iv_sha256": sha256(actual[1]),
                }
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build), indent=2))
