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
from check_x25519_add_linked_images import loaded_code, macho_code_at, model_code, pe_code_at, symbol
from check_keccak_linked_images import sha256
from check_x86_sha256_artifacts import archive_binding

INVERT = "crypto_x25519_invert"
MULTIPLY = "crypto_x25519_mul"
TARGETS = {
    "x86_64": ("X86_64", 221, 545, 0x57, 62),
    "arm64": ("ARM64", 184, 592, 0x48, 183),
    "riscv64": ("RISCV64", 176, 660, 0x3e, 243),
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
    return model_code(re.sub(r"--.*$", "", source, flags=re.M), f"{namespace}.instructions", size), mul_offset, exp_offset, (first, second)


def return_suffix(source, symbol):
    fields = re.findall(r"^def returnFetchSuffix : BitVec 16 := 0x([0-9a-f]{4})$", source, re.M)
    require(len(fields) == 1, f"missing unique {symbol} compressed-return fetch continuation")
    return int(fields[0], 16).to_bytes(2, "little")


def linked_routines(binary, os_name, isa, machine, nm, size, mul_size, suffix, mul_suffix, exp_offset):
    if os_name == "linux":
        entry, code = loaded_code(binary, machine, size, nm, leaf=INVERT, suffix=suffix)
        mul_entry, mul_code = loaded_code(binary, machine, mul_size, nm, leaf=MULTIPLY, suffix=mul_suffix)
        table = elf_executable_bytes(binary, entry + exp_offset, len(EXPONENT))
    else:
        extract = macho_code_at if os_name == "macos" else pe_code_at
        entry, _ = symbol(binary, nm, leaf=INVERT)
        mul_entry, _ = symbol(binary, nm, leaf=MULTIPLY)
        span = extract(binary, isa, entry, exp_offset + len(EXPONENT), leaf=INVERT)
        code, table = span[:size], span[exp_offset:]
        mul_code = extract(binary, isa, mul_entry, mul_size, leaf=MULTIPLY)
    return entry, code, mul_entry, mul_code, table


def check(build, nm="llvm-nm", root=ROOT, linker="ld64.lld"):
    source = (root / "lean/Models/X25519InvertImage.lean").read_text()
    mul_source = (root / "lean/Models/X25519MulStandardImage.lean").read_text()
    exponent = re.search(r"^def exponentBytes : Array UInt8 :=\n\s*#\[([^\]]+)\]$", source, re.M)
    require(exponent is not None, "missing inversion exponent in Lean")
    model_exponent = bytes(int(x, 16) for x in re.findall(r"0x([0-9a-f]{2})\b", exponent[1]))
    require(model_exponent == EXPONENT, "Lean inversion exponent is not 2^255 - 21")
    report = {}
    with TemporaryDirectory() as temporary:
        for isa, (namespace, size, mul_size, exponent_site, machine) in TARGETS.items():
            expected, mul_offset, exp_offset, calls = lean_layout(source, namespace, size)
            expected_mul = model_code(mul_source, f"{namespace}.instructions", mul_size)
            suffix = return_suffix(source, INVERT) if isa == "riscv64" else b""
            mul_suffix = return_suffix(mul_source, MULTIPLY) if isa == "riscv64" else b""
            os_names = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for os_name in os_names:
                directory = build / f"{os_name}-{isa}"
                for variant in variants:
                    target = directory.name + variant
                    archive_path = directory / f"libasm-crypto{variant}.a"
                    archive = archive_path.read_bytes()
                    object_bytes = (directory / "x25519.o").read_bytes()
                    if not variant:
                        require(archive_object(archive, "x25519.o") == object_bytes,
                                f"{target}: archive member differs")
                    public = "_crypto_x25519" if os_name == "macos" else "crypto_x25519"
                    binding = archive_binding(os_name, archive, object_bytes, public.encode(), member_name="x25519.o")
                    relink = Path(temporary) / target
                    if os_name == "macos":
                        cmd = [linker, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                               "-no_uuid", "-e", public, "-u", public, "-o", relink, archive_path]
                        binaries = {"relink": relink}
                    elif os_name == "linux":
                        cmd = ["ld.lld", f"--entry={public}", "-Ttext=0x220000",
                               archive_path, "-o", relink]
                        binaries = {"runner": directory / f"runner{variant}", "relink": relink}
                    else:
                        cpu = "arm64" if isa == "arm64" else "x64"
                        cmd = ["lld-link", f"/machine:{cpu}", f"/entry:{public}", "/subsystem:console",
                               "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{relink}", archive_path]
                        binaries = {"runner": directory / f"runner{variant}.exe", "relink": relink}
                    subprocess.run(cmd, check=True, capture_output=True)
                    images = {}
                    for name, binary in binaries.items():
                        entry, code, mul_entry, mul_code, table = linked_routines(
                            binary, os_name, isa, machine, nm, size, mul_size, suffix, mul_suffix, exp_offset)
                        require(code == expected, f"{target}: {name} inversion instructions differ from Lean")
                        require(mul_code == expected_mul, f"{target}: {name} multiply instructions differ from Lean")
                        require(mul_entry == entry + mul_offset, f"{target}: {name} multiply offset differs from Lean")
                        require(all(entry + decode_call(isa, code, site) == mul_entry for site in calls),
                                f"{target}: {name} inversion does not call the verified multiplication")
                        require(table == model_exponent and decode_exponent(isa, code, exponent_site) == exp_offset,
                                f"{target}: {name} inversion does not read its modeled exponent")
                        require(isa != "riscv64" or entry % 8 == 0, f"{target}: {name} RV64 entry alignment")
                        images[name] = {
                            "sha256": sha256(binary.read_bytes()), "entry_address": entry,
                            "multiply_entry_address": mul_entry,
                        }
                    report[target] = {
                        "archive_sha256": sha256(archive),
                        "archive_entry": binding,
                        "object_sha256": sha256(object_bytes),
                        "instruction_sha256": sha256(expected),
                        "fetch_suffix": suffix.hex(),
                        "multiply_instruction_sha256": sha256(expected_mul),
                        "multiply_fetch_suffix": mul_suffix.hex(),
                        "multiply_call_offsets": list(calls),
                        "exponent_offset": exp_offset,
                        "exponent_hex": model_exponent.hex(),
                        "images": images,
                    }
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--linker", default="ld64.lld")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, linker=args.linker), indent=2, sort_keys=True))
