#!/usr/bin/env python3
"""Bind each linked GHASH leaf to the instruction chunks checked in Lean."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_aes128_ctr_linked_images import object_text
from check_arm64_artifacts import require
from check_hmac_linked_images import read_images
from check_x25519_add_linked_images import (
    archive_binding, archive_object, macho_code, object_code, pe_code, sha256, symbol,
)

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/AES128GHASHImage.lean"
LEAF = "crypto_aes128_ghash"
ENTRY = "crypto_aes128_gcm_ae"
MEMBER = "aes.o"
LAYOUT = {"arm64": (183, 0xd4), "x86_64": (62, 0xf5), "riscv64": (243, 0x2da)}


def model_chunks(source, isa, size):
    declaration = re.search(
        rf"^def {isa} : List \(Nat × Array UInt8\) := \[\n(.*?)\n\]", source, re.M | re.S
    )
    require(declaration is not None, f"missing Lean GHASH image for {isa}")
    offset = 0
    instructions = []
    for line in declaration[1].splitlines():
        row = re.fullmatch(r"  \(0x([0-9a-f]+), #\[((?:0x[0-9a-f]{2}, )*0x[0-9a-f]{2})\]\),?", line)
        require(row is not None and int(row[1], 16) == offset,
                f"{isa}: invalid Lean GHASH instruction offset at {offset:#x}")
        encoded = bytes(int(b, 16) for b in row[2].split(", "))
        instructions.append(encoded)
        offset += len(encoded)
    require(offset == size, f"{isa}: wrong GHASH code extent")
    return instructions


def linked_chunks(isa, path, entry, code, objdump):
    end = entry + len(code)
    listing = subprocess.check_output(
        [objdump, "-d", "--no-show-raw-insn", f"--start-address={entry}", f"--stop-address={end}", path],
        text=True,
    )
    boundaries = []
    for row in listing.splitlines():
        match = re.match(r"^\s*([0-9a-f]+):\s+\S", row)
        if match and entry <= (address := int(match[1], 16)) < end:
            boundaries.append(address - entry)
    require(boundaries and boundaries[0] == 0 and boundaries == sorted(set(boundaries)),
            f"{path}: invalid GHASH instruction boundaries")
    chunks = [code[a:b] for a, b in zip(boundaries, boundaries[1:] + [len(code)])]
    valid_widths = {"arm64": (4,), "riscv64": (2, 4), "x86_64": range(1, 16)}
    require(all(len(chunk) in valid_widths[isa] for chunk in chunks),
            f"{path}: invalid {isa} GHASH instruction width")
    return chunks


def rv_object_code(obj, size, instructions, nm, objdump):
    entry, extent = symbol(obj, nm, leaf=LEAF, elf=True)
    require(size == extent, f"{obj}: wrong GHASH object extent")
    code = object_text(objdump, obj, ".text")[entry:entry + size]
    by_offset = {}
    cursor = 0
    for instruction in instructions:
        by_offset[cursor] = instruction
        cursor += len(instruction)

    symbols = {}
    for row in subprocess.check_output([nm, "-a", "-n", obj], text=True).splitlines():
        found = re.fullmatch(r"([0-9a-f]+) t (\S+)", row)
        if found:
            symbols.setdefault(found[2], []).append(int(found[1], 16))

    in_text = False
    seen = set()
    for row in subprocess.check_output([objdump, "-r", obj], text=True).splitlines():
        header = re.fullmatch(r"RELOCATION RECORDS FOR \[([\w.]+)\]:", row)
        if header:
            in_text = header[1] == ".text"
            continue
        if not in_text or not row or row.startswith("OFFSET"):
            continue
        found = re.fullmatch(r"([0-9a-f]+)\s+(\w+)\s+(\S+)", row.strip())
        require(found is not None, f"{obj}: malformed text relocation")
        pos, kind, destination = int(found[1], 16), found[2], found[3]
        if not entry <= pos < entry + size:
            continue
        offset = pos - entry
        labels = symbols.get(destination, [])
        require(offset in by_offset and offset not in seen and len(labels) == 1 and
                labels[0] - entry in by_offset, f"{obj}: GHASH relocation must target a local GHASH instruction")
        expected = by_offset[offset]
        word = int.from_bytes(expected, "little")
        if kind == "R_RISCV_BRANCH":
            require(len(expected) == 4 and word & 0x7f == 0x63,
                    f"{obj}: invalid GHASH branch relocation")
            field = ((word >> 31) << 12) | ((word >> 7 & 1) << 11) | (
                (word >> 25 & 0x3f) << 5) | ((word >> 8 & 0xf) << 1)
            mask, sign = 0xfe000f80, 0x1000
        elif kind == "R_RISCV_RVC_JUMP":
            require(len(expected) == 2 and word & 0xe003 == 0xa001,
                    f"{obj}: invalid GHASH jump relocation")
            field = ((word >> 12 & 1) << 11) | ((word >> 8 & 1) << 10) | (
                (word >> 9 & 3) << 8) | ((word >> 6 & 1) << 7) | ((word >> 7 & 1) << 6) | (
                (word >> 2 & 1) << 5) | ((word >> 11 & 1) << 4) | ((word >> 3 & 7) << 1)
            mask, sign = 0x1ffc, 0x800
        else:
            raise ValueError(f"{obj}: unsupported GHASH relocation {kind}")
        delta = (field ^ sign) - sign
        prior = int.from_bytes(code[offset:offset + len(expected)], "little")
        require(pos + delta == labels[0] and prior & ~mask == word & ~mask,
                f"{obj}: GHASH relocation changes the modeled instruction or target")
        code[offset:offset + len(expected)] = expected
        seen.add(offset)
    return entry, bytes(code)


def elf_code(path, machine, size, nm, suffix):
    return read_images(path, nm, machine, 0, 0, {"ghash": (LEAF, "t")},
                       extended={"ghash": (size, size + suffix)})["ghash"]


def check(build, nm="llvm-nm", root=ROOT, *, objdump="llvm-objdump",
          lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    source = (root / IMAGE).read_text(encoding="utf-8")
    receipt = {}
    with TemporaryDirectory() as temporary:
        for isa, (machine, size) in LAYOUT.items():
            instructions = model_chunks(source, isa, size)
            expected = b"".join(instructions)
            systems = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for system in systems:
                target = f"{system}-{isa}"
                directory = build / target
                obj = directory / MEMBER
                archive_path = directory / "libasm-crypto.a"
                archive = archive_path.read_bytes()
                obj_bytes = obj.read_bytes()
                require(archive_object(archive, MEMBER) == obj_bytes,
                        f"{target}: archive member differs from the built object")
                exported = ("_" if system == "macos" else "") + ENTRY
                index = archive_binding(system, archive, obj_bytes, exported.encode(), MEMBER)
                if isa == "riscv64":
                    entry, raw = rv_object_code(obj, size, instructions, nm, objdump)
                else:
                    entry, raw = object_code(obj, system, size, nm, objdump, leaf=LEAF)
                require(raw == expected, f"{target}: object GHASH bytes differ from Lean")
                relink = Path(temporary) / target
                suffix = 2 if isa == "riscv64" else 0
                if system == "linux":
                    linker = [lld, f"--entry={exported}", "-Ttext=0x220000", "-o", relink, archive_path]
                    runner = directory / "runner"
                    load = lambda path: elf_code(path, machine, size, nm, suffix)
                elif system == "windows":
                    cpu = "arm64" if isa == "arm64" else "x64"
                    linker = [lld_link, f"/machine:{cpu}", f"/entry:{exported}", "/subsystem:console",
                              "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{relink}", archive_path]
                    runner = directory / "runner.exe"
                    load = lambda path: pe_code(path, isa, size, nm, leaf=LEAF)
                else:
                    linker = [ld64, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                              "-no_uuid", "-e", exported, "-u", exported, "-o", relink, archive_path]
                    runner = None
                    load = lambda path: macho_code(path, isa, size, nm, leaf=LEAF)
                subprocess.run(linker, check=True)
                relink_entry, mapped = load(relink)
                linked = mapped[:size]
                require(linked == expected, f"{target}: relinked GHASH bytes differ from Lean")
                require(linked_chunks(isa, relink, relink_entry, linked, objdump) == instructions,
                        f"{target}: relinked GHASH boundaries differ from Lean")
                evidence = {
                    "archive_entry": index,
                    "archive_sha256": sha256(archive),
                    "object_sha256": sha256(obj_bytes),
                    "object_entry": entry,
                    "code_sha256": sha256(linked),
                    "relink_entry": relink_entry,
                    "relink_sha256": sha256(relink.read_bytes()),
                }
                if suffix:
                    evidence["relink_return_fetch_suffix"] = mapped[size:].hex()
                if runner is not None:
                    runner_entry, linked_runner = load(runner)
                    if suffix:
                        evidence["runner_return_fetch_suffix"] = linked_runner[size:].hex()
                    require(linked_runner[:size] == expected, f"{target}: runner GHASH bytes differ from Lean")
                    evidence.update(runner_entry=runner_entry, runner_sha256=sha256(runner.read_bytes()))
                receipt[target] = evidence
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build), indent=2, sort_keys=True))
