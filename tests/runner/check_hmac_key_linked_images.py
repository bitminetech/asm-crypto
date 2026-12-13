#!/usr/bin/env python3
"""Check the linked HMAC key helper and its true SHA-256 call in all profiles."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_hmac_linked_images import read_images
from check_sha256_linked_images import MACHINES, PE_MACHINES, check_target
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
KEY = "crypto_hmac_key"
CALLER = "crypto_hmac_sha256"
CALL_AT = {"arm64": 0x74, "x86_64": 0x3f, "riscv64": 0x86}
ENTRY_CALL_AT = {"arm64": 0x50, "x86_64": 0x40, "riscv64": 0x42}
NAMESPACES = {"arm64": "ARM64", "x86_64": "X86_64", "riscv64": "RISCV64"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def modeled(root, isa, name):
    source = (root / "lean/Models/HMACSHA256Image.lean").read_text()
    ns = NAMESPACES[isa]
    block = re.search(rf"namespace {ns}\n(.*?)\nend {ns}\b", source, re.S)
    require(block is not None, f"missing {ns} image")
    region = re.search(rf"def {name} : Routine := ⟨[+-]?\d+, #\[(.*?)\]⟩", block[1], re.S)
    require(region is not None, f"missing {ns}.{name} byte image")
    fields = region[1].split(",")
    require(all(re.fullmatch(r"\s*0x[\da-f]{2}\s*", field) for field in fields),
            f"unexpected {ns}.{name} byte encoding")
    return bytes(int(field, 16) for field in fields)



def profile_layout(root, isa, os_name, variant):
    source = (root / "lean/Models/HMACKeyProfiles.lean").read_text()
    if isa == "riscv64":
        offset = re.search(r"^def riscvSHAOffset : Int := (-?\d+)$", source, re.M)
        suffix = re.search(r"^def riscvReturnFetchSuffix : Array UInt8 := #\[(.*?)\]$", source, re.M)
        require(offset is not None and suffix is not None, "missing RV64 Lean profile layout")
        return int(offset[1]), bytes(int(field.strip(), 16) for field in suffix[1].split(","))
    prefix = "arm" if isa == "arm64" else "x86"
    definition = re.search(rf"^def {prefix}SHAOffset : System → Bool → Int\n((?:  \|[^\n]+\n)+)",
                           source, re.M)
    require(definition is not None, f"missing {prefix} Lean profile layout")
    accelerated = "true" if variant else "false"
    offset = re.search(rf"^  \| \.{os_name}, (?:{accelerated}|_) => (-?\d+)$", definition[1], re.M)
    require(offset is not None, f"missing {os_name}-{isa}{variant} Lean profile displacement")
    return int(offset[1]), b""


def call_target(isa, code, offset, address):
    pc = address + offset
    if isa == "x86_64":
        require(code[offset] == 0xe8, "expected direct CALL")
        disp = int.from_bytes(code[offset + 1:offset + 5], "little", signed=True)
        return pc + 5 + disp
    word = int.from_bytes(code[offset:offset + 4], "little")
    if isa == "arm64":
        require(word >> 26 == 0b100101, "expected immediate BL")
        imm = word & ((1 << 26) - 1)
        disp = (imm - (1 << 26) if imm >> 25 else imm) * 4
    else:
        require(word & 0xfff == 0x0ef, "expected JAL through x1")
        imm = ((word >> 31) << 20) | (((word >> 12) & 255) << 12)
        imm |= (((word >> 20) & 1) << 11) | (((word >> 21) & 1023) << 1)
        disp = imm - (1 << 21) if imm >> 20 else imm
    return pc + disp


def compare(isa, actual, expected, address, sha_address):
    require(len(actual) == len(expected), "wrong HMAC key mapped extent")
    site = CALL_AT[isa]
    require(call_target(isa, actual, site, address) == sha_address,
            "HMAC key call does not target the checked profile's SHA-256 entry")
    tail = site + (5 if isa == "x86_64" else 4)
    require(actual[:site] == expected[:site] and actual[tail:] == expected[tail:],
            "HMAC key instruction or RV64 return fetch suffix differs from Lean")


def profile(root, build, isa, os_name, variant, binary, nm, *, mutate_in=None):
    directory = build / f"{os_name}-{isa}"
    code = modeled(root, isa, "key")
    sha_offset, suffix = profile_layout(root, isa, os_name, variant)
    caller_bytes = modeled(root, isa, "entry")
    sha = check_target(directory, binary, os_name, isa, variant, root, nm)
    sha_address = sha["routines"]["crypto_sha256"]["entry_address"]
    if os_name == "linux":
        regions = {"key": (KEY, "t"), "caller": (CALLER, "T")}
        extended = {"key": (len(code), len(code) + len(suffix))} if suffix else {}
        images = read_images(binary, nm, MACHINES[isa], 0, 0, regions, extended=extended)
        address, actual = images["key"]
        caller, caller_code = images["caller"]
    elif os_name == "macos":
        address, actual = symbol_bytes_macho(binary, isa, len(code), nm, KEY)
        caller, caller_code = symbol_bytes_macho(binary, isa, len(caller_bytes), nm, "_" + CALLER, symbol_kind="T")
    else:
        machine = PE_MACHINES[isa]
        address, actual = symbol_bytes_pe(binary, machine, len(code), nm, KEY)
        caller, caller_code = symbol_bytes_pe(binary, machine, len(caller_bytes), nm, CALLER, symbol_kind="T")
    require(address % 16 == 0, "incorrect HMAC key entry alignment")
    require(call_target(isa, caller_code, ENTRY_CALL_AT[isa], caller) == address,
            "linked HMAC caller does not enter the mapped key helper")
    compare(isa, actual, code + suffix, address, sha_address)
    require(sha_address - address == sha_offset, "HMAC key SHA-256 placement differs from Lean")
    archive = (directory / f"libasm-crypto{variant}.a").read_bytes()
    obj = (directory / "hmac.o").read_bytes()
    symbol = ("_" + CALLER if os_name == "macos" else CALLER).encode()
    member = archive_binding(os_name, archive, obj, symbol, "hmac.o")
    sha["routines"][KEY] = {
        "entry_address": address,
        "code_bytes": len(code),
        "instruction_sha256": digest(actual[:len(code)]),
        "image_sha256": digest(actual),
        "archive_entry": member,
        "object_sha256": digest(obj),
        "call_pc": address + CALL_AT[isa],
        "call_target": sha_address,
        "sha_entry_relative": sha_offset,
        "fetch_suffix_bytes": len(suffix),
    }
    if mutate_in is not None:
        image = binary.read_bytes()
        start = image.find(actual)
        require(start >= 0 and image.find(actual, start + 1) < 0,
                "linked helper image must have one file occurrence")
        caller_start = image.find(caller_code)
        require(caller_start >= 0 and image.find(caller_code, caller_start + 1) < 0,
                "linked HMAC caller image must have one file occurrence")
        disp_byte = 1 if isa == "x86_64" else 2
        changes = [
            (start, "HMAC key instruction or RV64 return fetch suffix differs from Lean"),
            (start + CALL_AT[isa] + disp_byte,
             "HMAC key call does not target the checked profile's SHA-256 entry"),
            (caller_start + ENTRY_CALL_AT[isa] + disp_byte,
             "linked HMAC caller does not enter the mapped key helper"),
        ]
        if suffix:
            changes.append((start + len(code), "HMAC key instruction or RV64 return fetch suffix differs from Lean"))
        for i, reason in changes:
            changed = mutate_in / f"{binary.name}.mutation-{i}"
            changed.write_bytes(image[:i] + bytes([image[i] ^ 1]) + image[i + 1:])
            try:
                profile(root, build, isa, os_name, variant, changed, nm)
            except ValueError as error:
                require(str(error) == reason, f"mutation rejected by the wrong gate: {error}")
            else:
                raise ValueError(f"{binary}: HMAC key mutation at offset {i} was accepted")
    return sha


def check(build, root=ROOT, *, nm="llvm-nm", linker="ld64.lld", mutations=False):
    profiles = {}
    with TemporaryDirectory() as scratch:
        for isa in NAMESPACES:
            systems = ("linux", "windows", "macos") if isa != "riscv64" else ("linux",)
            for os_name in systems:
                target = f"{os_name}-{isa}"
                directory = build / target
                for variant in ("", "-sha") if isa != "riscv64" else ("",):
                    name = target + variant
                    if os_name == "macos":
                        binary = Path(scratch) / name
                        archive = directory / f"libasm-crypto{variant}.a"
                        symbol = "_" + CALLER
                        subprocess.run([linker, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                                        "-no_uuid", "-e", symbol, "-u", symbol, "-o", binary, archive],
                                       check=True, capture_output=True)
                    else:
                        extension = ".exe" if os_name == "windows" else ""
                        binary = directory / (f"runner{variant}" + extension)
                    profiles[name] = profile(
                        root, build, isa, os_name, variant, binary, nm,
                        mutate_in=Path(scratch) if mutations else None)
    return profiles


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.root, mutations=args.mutations), indent=2, sort_keys=True))
