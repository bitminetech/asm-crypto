#!/usr/bin/env python3
"""Bind the SHA-512 compressor leaf and round literals to exact linked images."""

import argparse
import json
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp_neg_linked_images import elf_executable_bytes
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_hmac_linked_images import read_images
from check_keccak_linked_images import sha256
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/SHA512BlocksImage.lean"
SYMBOL = "crypto_sha512_blocks"
ANCHOR = "crypto_sha512"
TARGETS = {
    "x86_64": ("X86_64", 62, 0x8664, 1135, 1136, 0xAD),
    "arm64": ("ARM64", 183, 0xAA64, 932, 936, 0x7C),
    "riscv64": ("RISCV64", 243, None, 1538, 1544, 0xEE),
}
STARTS = re.compile(r"^\s*([0-9a-f]+):\s+\S", re.M)


def signed(value, width):
    return value - (1 << width) if value >> (width - 1) else value


def table_offset(isa, code, at):
    if isa == "x86_64":
        rex, opcode, modrm = code[at:at + 3]
        require(rex == 0x48 and opcode == 0x8D and modrm == 0x0D, "expected RIP-relative LEA to rcx")
        return at + 7 + int.from_bytes(code[at + 3:at + 7], "little", signed=True)
    word = int.from_bytes(code[at:at + 4], "little")
    if isa == "arm64":
        require(word & 0x9F00001F == 0x10000003, "expected ADR to x3")
        encoded = (((word >> 5) & 0x7FFFF) << 2) | ((word >> 29) & 3)
        return at + signed(encoded, 21)
    following = int.from_bytes(code[at + 4:at + 8], "little")
    dest = (word >> 7) & 31
    require(word & 127 == 0x17 and following & 0x707F == 0x13
            and (following >> 7) & 31 == dest and (following >> 15) & 31 == dest,
            "expected matching AUIPC and ADDI")
    return at + signed(word >> 12, 20) * 4096 + signed(following >> 20, 12)


def round_constants():
    def floor_cube_root(value):
        lower, upper = 0, 1 << 68
        while upper - lower > 1:
            middle = (lower + upper) // 2
            if middle ** 3 <= value:
                lower = middle
            else:
                upper = middle
        return lower

    primes = [n for n in range(2, 410) if all(n % d for d in range(2, isqrt(n) + 1))]
    require(len(primes) == 80, "expected the first 80 primes for FIPS 180-4 K words")
    return b"".join((floor_cube_root(prime << 192) % (1 << 64)).to_bytes(8, "little") for prime in primes)


def recorded(source, name):
    match = re.search(rf"^def {name} : List \(Array UInt8\) := \[\n(.*?)^\]", source, re.M | re.S)
    require(match is not None, f"missing Lean instruction list {name}")
    rows = re.findall(r"#\[([^]]+)\]", match[1])
    return [bytes(int(value, 16) for value in re.findall(r"0x([0-9a-f]{2})\b", row)) for row in rows]


def check_image(binary, isa, os_name, expected, suffix, nm, objdump):
    _, machine, coff, width, literals, table_site = TARGETS[isa]
    limit = literals + 640
    if os_name == "linux":
        address, body = read_images(binary, nm, machine, 0, 0, {SYMBOL: (SYMBOL, "t")})[SYMBOL]
        require(len(body) == width, f"{binary}: linked compressor ELF size differs")
        raw = elf_executable_bytes(binary, address, limit)
        require(raw[:width] == body, f"{binary}: ELF symbol bytes differ from executable segment")
    elif os_name == "macos":
        address, raw = symbol_bytes_macho(binary, isa, limit, nm, SYMBOL, symbol_kind="t")
    else:
        address, raw = symbol_bytes_pe(binary, coff, limit, nm, SYMBOL, symbol_kind="t")
    code = raw[:width]
    require(code == b"".join(expected), f"{binary}: linked compressor instructions differ from Lean")
    require(raw[width:width + len(suffix)] == suffix, f"{binary}: RV64 fetch suffix differs")
    require(table_offset(isa, code, table_site) == literals, f"{binary}: linked round table displacement differs")
    table = raw[literals:limit]
    require(table == round_constants(), f"{binary}: linked round table differs from FIPS 180-4")
    listing = subprocess.check_output(
        [objdump, "--disassemble", "--no-show-raw-insn", f"--start-address={address:#x}",
         f"--stop-address={address + width:#x}", binary], text=True,
    )
    starts = sorted({int(pc, 16) - address for pc in STARTS.findall(listing)
                     if address <= int(pc, 16) < address + width})
    offsets, next_offset = [], 0
    for parcel in expected:
        offsets.append(next_offset)
        next_offset += len(parcel)
    require(starts == offsets, f"{binary}: linked instruction boundaries differ from Lean")
    return {
        "entry_address": address, "table_address": address + literals,
        "artifact_sha256": sha256(binary.read_bytes()), "code_sha256": sha256(code),
        "table_sha256": sha256(table), "fetch_suffix": suffix.hex(),
    }


def check(build, root=ROOT, nm="llvm-nm", objdump="llvm-objdump", elflink="ld.lld", machlink="ld64.lld", pelink="lld-link"):
    source = (root / IMAGE).read_text()
    report = {}
    with TemporaryDirectory() as scratch:
        for isa, (name, _, _, width, _, _) in TARGETS.items():
            expected = recorded(source, name)
            require(sum(map(len, expected)) == width, f"{isa}: Lean compressor size differs")
            suffix = b""
            if isa == "riscv64":
                match = re.search(r"^def RISCV64FetchSuffix : Array UInt8 := #\[([^]]+)\]", source, re.M)
                require(match is not None, "missing Lean RV64 fetch suffix")
                suffix = bytes(int(value, 16) for value in re.findall(r"0x([0-9a-f]{2})", match[1]))
                require(len(suffix) == 2, "RV64 suffix must cover the final compressed fetch")
            platforms = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for os_name, variant in ((os, suffix) for os in platforms for suffix in variants):
                target = f"{os_name}-{isa}{variant}"
                directory = build / f"{os_name}-{isa}"
                archive = directory / f"libasm-crypto{variant}.a"
                obj = directory / "sha512.o"
                packed = archive.read_bytes()
                member = obj.read_bytes()
                entry = ("_" if os_name == "macos" else "") + ANCHOR
                binding = archive_binding(os_name, packed, member, entry.encode(), obj.name)
                runner = directory / (f"runner{variant}.exe" if os_name == "windows" else f"runner{variant}")
                linked = Path(scratch) / target
                if os_name == "linux":
                    args = [elflink, f"--entry={entry}", "-Ttext=0x220000", "-o", linked, archive]
                elif os_name == "macos":
                    args = [machlink, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                            "-no_uuid", "-e", entry, "-u", entry, "-o", linked, archive]
                else:
                    machine = "arm64" if isa == "arm64" else "x64"
                    args = [pelink, f"/machine:{machine}", f"/entry:{entry}", "/subsystem:console",
                            "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{linked}", archive]
                subprocess.run(args, check=True, capture_output=True)
                row = check_image(linked, isa, os_name, expected, suffix, nm, objdump)
                if os_name != "macos" or runner.is_file():
                    actual = check_image(runner, isa, os_name, expected, suffix, nm, objdump)
                    row.update({f"runner_{key}": value for key, value in actual.items()})
                report[target] = {
                    **row, "archive_entry": binding, "archive_sha256": sha256(packed), "object_sha256": sha256(member),
                }
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build), indent=2))
