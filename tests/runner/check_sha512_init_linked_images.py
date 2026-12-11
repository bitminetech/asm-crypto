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
from check_arm64_artifacts import require
from check_keccak_linked_images import sha256
from check_x86_sha256_artifacts import archive_binding
from check_x25519_add_linked_images import macho_code_at, pe_code_at

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/SHA512InitImage.lean"
ENTRY = "crypto_sha512_init"
TARGETS = {
    "arm64": ("ARM64", 183, 48, 0x878),
    "riscv64": ("RISCV64", 243, 80, 0xb38),
    "x86_64": ("X86", 62, 83, 0x9b0),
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


def check(build, nm="llvm-nm", root=ROOT, objdump="llvm-objdump", linker="ld.lld",
          lld_link="lld-link", ld64="ld64.lld"):
    source = (root / IMAGE).read_text()
    report = {}
    with TemporaryDirectory() as temporary:
        for isa, (name, _, size, iv_offset) in TARGETS.items():
            expected = (recorded(source, name, "Code"), recorded(source, name, "IV"))
            require(tuple(map(len, expected)) == (size, 64), f"{isa}: recorded init image has wrong width")
            supported = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for os_name, variant in ((os, suffix) for os in supported for suffix in variants):
                target = f"{os_name}-{isa}{variant}"
                directory = build / f"{os_name}-{isa}"
                obj = directory / "sha512.o"
                archive_path = directory / f"libasm-crypto{variant}.a"
                archive = archive_path.read_bytes()
                obj_bytes = obj.read_bytes()
                entry = ("_" if os_name == "macos" else "") + ENTRY
                binding = archive_binding(os_name, archive, obj_bytes, entry.encode(), "sha512.o")
                probe = Path(temporary) / target
                runner = None
                if os_name == "linux":
                    runner = directory / f"runner{variant}"
                    reader = lambda path: elf_image(path, isa, nm)
                    args = [linker, f"--entry={entry}", "-Ttext=0x220000", "-o", probe, archive_path]
                else:
                    _, object_image = native_image(obj, os_name, isa, nm, objdump)
                    require(object_image == expected, f"{target}: normalized object instructions or IV differ")
                    if os_name == "windows":
                        runner = directory / f"runner{variant}.exe"
                        machine = {"arm64": "arm64", "x86_64": "x64"}[isa]
                        byte_reader = pe_code_at
                        args = [lld_link, f"/machine:{machine}", f"/entry:{entry}", "/subsystem:console",
                                "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{probe}", archive_path]
                    else:
                        byte_reader = macho_code_at
                        args = [ld64, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                                "-no_uuid", "-e", entry, "-u", entry, "-o", probe, archive_path]

                    def reader(path):
                        start, _ = symbol(path, ENTRY, nm)
                        return start, (byte_reader(path, isa, start, size, leaf=ENTRY),
                                       byte_reader(path, isa, start + iv_offset, 64, leaf="SHA-512 IV"))

                subprocess.run(args, check=True, capture_output=True)
                probe_start, probe_image = reader(probe)
                require(probe_image == expected, f"{target}: relinked SHA-512 init instructions or IV differ from Lean")
                runner_report = {}
                if runner is not None:
                    start, actual = reader(runner)
                    require(actual == expected, f"{target}: runner instructions or IV differ from Lean")
                    runner_report = {"runner_entry_address": start, "runner_sha256": sha256(runner.read_bytes())}
                suffix = {}
                if isa == "riscv64":
                    for label, path, start in (("relink", probe, probe_start), ("runner", runner,
                                                   runner_report["runner_entry_address"])):
                        raw = path.read_bytes()
                        header = struct.unpack_from("<HHIQQQIHHHHHH", raw, 16)
                        suffix[label + "_return_fetch_suffix"] = loaded(raw, header, start + size, 2).hex()
                report[target] = {
                    **runner_report, **suffix, "relink_entry_address": probe_start, "archive_entry": binding,
                    "archive_sha256": sha256(archive), "object_sha256": sha256(obj_bytes),
                    "relink_sha256": sha256(probe.read_bytes()), "iv_offset": iv_offset,
                    "init_sha256": sha256(expected[0]), "iv_sha256": sha256(expected[1]),
                }
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build), indent=2))
