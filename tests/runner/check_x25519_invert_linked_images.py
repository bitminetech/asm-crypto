#!/usr/bin/env python3
"""Bind X25519 inversion, its linked multiplier calls, and its exponent to Lean."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import archive_object, require
from check_bls_fp_neg_linked_images import elf_executable_bytes, signed
from check_curve25519_sub_linked_images import recorded, symbol_bytes_macho, symbol_bytes_pe
from check_hmac_linked_images import read_images
from check_keccak_linked_images import sha256
from check_x86_sha256_artifacts import archive_binding

INVERT = "crypto_x25519_invert"
MULTIPLY = "crypto_x25519_mul"
TARGETS = {
    "x86_64": ("X86_64", 215, 540, 0x78, 62, 0x8664),
    "arm64": ("ARM64", 176, 588, 0x54, 183, 0xaa64),
    "riscv64": ("RISCV64", 180, 658, 0x54, 243, None),
}
EXPONENT = (2**255 - 21).to_bytes(32, "little")


def instruction_word(code, offset):
    return int.from_bytes(code[offset:offset+4], "little")


def decode_call(isa, code, offset):
    if isa == "x86_64":
        require(code[offset] == 0xe8, "expected CALL rel32")
        return offset + 5 + int.from_bytes(code[offset+1:offset+5], "little", signed=True)
    word = instruction_word(code, offset)
    if isa == "arm64":
        require(word >> 26 == 0x25, "expected BL imm26")
        return offset + signed(word & ((1 << 26) - 1), 26) * 4
    require(word & 0xfff == 0xef, "expected JAL ra")
    displacement = ((word >> 31) << 20) | (((word >> 12) & 255) << 12)
    displacement |= (((word >> 20) & 1) << 11) | (((word >> 21) & 1023) << 1)
    return offset + signed(displacement, 21)


def decode_exponent(isa, code, offset):
    if isa == "x86_64":
        require(code[offset:offset+3] == bytes.fromhex("48 8d 15"), "expected LEA RIP relative")
        return offset + 7 + int.from_bytes(code[offset+3:offset+7], "little", signed=True)
    word = instruction_word(code, offset)
    if isa == "arm64":
        require(word & 0x9f00001f == 0x10000009, "expected ADR x9")
        displacement = (((word >> 5) & 0x7ffff) << 2) | ((word >> 29) & 3)
        return offset + signed(displacement, 21)
    following = instruction_word(code, offset + 4)
    require(word & 0xfff == 0x317 and following & 0xfffff == 0x30313,
            "expected AUIPC/ADDI t1")
    return offset + signed(word >> 12, 20) * 4096 + signed(following >> 20, 12)



def lean_layout(source, namespace, size):
    ns = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", source, re.M | re.S)
    require(ns is not None, f"missing {namespace} inversion image")
    layout = re.search(
        r"^def multiplyOffset : Nat := (\d+)\n"
        r"def exponentOffset : Nat := (\d+)\n"
        r"def multiplyCallOffsets : List Nat := \[(\d+), (\d+)\]$", ns[1], re.M)
    require(layout is not None, f"missing {namespace} linked inversion offsets")
    mul_offset, exp_offset, first, second = map(int, layout.groups())
    return recorded(re.sub(r"--.*$", "", source, flags=re.M), namespace, size), mul_offset, exp_offset, (first, second)


def return_suffix(source, symbol):
    fields = re.findall(r"^def returnFetchSuffix : BitVec 16 := 0x([0-9a-f]{4})$", source, re.M)
    require(len(fields) == 1, f"missing unique {symbol} compressed-return fetch continuation")
    return int(fields[0], 16).to_bytes(2, "little")


def check(build, nm="llvm-nm", root=ROOT, linker="ld64.lld"):
    source = (root / "lean/Models/X25519InvertImage.lean").read_text()
    mul_source = (root / "lean/Models/X25519MulImage.lean").read_text()
    exponent = re.search(r"^def exponentBytes : Array UInt8 :=\n\s*#\[([^\]]+)\]$", source, re.M)
    require(exponent is not None, "missing inversion exponent in Lean")
    model_exponent = bytes(int(x, 16) for x in re.findall(r"0x([0-9a-f]{2})\b", exponent[1]))
    require(model_exponent == EXPONENT, "Lean inversion exponent is not 2^255 - 21")
    report = {}
    with TemporaryDirectory() as temporary:
        for isa, (namespace, size, mul_size, exponent_site, elf_machine, pe_machine) in TARGETS.items():
            expected, mul_offset, exp_offset, calls = lean_layout(source, namespace, size)
            expected_mul = recorded(mul_source, namespace, mul_size)
            suffix = return_suffix(source, INVERT) if isa == "riscv64" else b""
            mul_suffix = return_suffix(mul_source, MULTIPLY) if isa == "riscv64" else b""
            os_names = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for os_name in os_names:
                target = f"{os_name}-{isa}"
                directory = build / target
                archive_path = directory / "libasm-crypto.a"
                archive = archive_path.read_bytes()
                object_bytes = (directory / "x25519.o").read_bytes()
                require(archive_object(archive, "x25519.o") == object_bytes, f"{target}: archive member differs")
                public = b"_crypto_x25519" if os_name == "macos" else b"crypto_x25519"
                binding = archive_binding(os_name, archive, object_bytes, public, member_name="x25519.o")
                binary = directory / ("runner.exe" if os_name == "windows" else "runner")
                if os_name == "linux":
                    names = {symbol: (symbol, "t") for symbol in (INVERT, MULTIPLY)}
                    extended = {INVERT: (size, size + 2), MULTIPLY: (mul_size, mul_size + 2)} if suffix else {}
                    linked = read_images(binary, nm, elf_machine, 0, 0, names, extended=extended)
                    entry, code = linked[INVERT]
                    mul_entry, mul_code = linked[MULTIPLY]
                    table = elf_executable_bytes(binary, entry + exp_offset, len(EXPONENT))
                else:
                    if os_name == "macos" and not binary.is_file():
                        binary = Path(temporary) / target
                        static = [] if Path(linker).name == "ld64.lld" else ["-static"]
                        subprocess.run([linker, "-arch", isa, *static, "-platform_version", "macos", "12.0", "12.0",
                                        "-no_uuid", "-e", public, "-u", public, "-o", binary, archive_path],
                                       check=True, capture_output=True)
                    if os_name == "macos":
                        def extract(symbol, byte_count):
                            return symbol_bytes_macho(binary, isa, byte_count, nm, symbol)
                    else:
                        def extract(symbol, byte_count):
                            return symbol_bytes_pe(binary, pe_machine, byte_count, nm, symbol)
                    entry, span = extract(INVERT, exp_offset + len(EXPONENT))
                    code, table = span[:size], span[exp_offset:]
                    mul_entry, mul_code = extract(MULTIPLY, mul_size)
                require(code == expected + suffix, f"{target}: linked inversion instructions differ from Lean")
                require(mul_code == expected_mul + mul_suffix, f"{target}: linked multiplication instructions differ from Lean")
                require(mul_entry == entry + mul_offset, f"{target}: linked multiplication symbol offset differs from Lean")
                require(all(entry + decode_call(isa, code, site) == mul_entry for site in calls),
                        f"{target}: inversion does not call its proved multiplication symbol")
                require(table == model_exponent and decode_exponent(isa, code, exponent_site) == exp_offset,
                        f"{target}: inversion does not read the proved exponent bytes")
                report[target] = {
                    "archive_sha256": sha256(archive),
                    "linked_artifact_sha256": sha256(binary.read_bytes()),
                    "routines": {INVERT: {
                        "entry_address": entry,
                        "archive_entry": binding,
                        "object_sha256": sha256(object_bytes),
                        "instruction_sha256": sha256(code[:size]),
                        "fetch_suffix": suffix.hex(),
                        "multiply_entry_address": mul_entry,
                        "multiply_instruction_sha256": sha256(mul_code[:mul_size]),
                        "multiply_fetch_suffix": mul_suffix.hex(),
                        "multiply_call_offsets": list(calls),
                        "exponent_offset": exp_offset,
                        "exponent_hex": table.hex(),
                    }},
                }
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--linker", default="ld64.lld")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, linker=args.linker), indent=2, sort_keys=True))
