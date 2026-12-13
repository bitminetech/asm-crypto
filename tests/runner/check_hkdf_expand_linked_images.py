#!/usr/bin/env python3
"""Check the linked HKDF expand body, its two calls and nested SHA-256."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_hmac_entry_linked_images import FINISH, HMAC, KEY, check as check_entry
from check_hmac_key_linked_images import (
    MACHINES, NAMESPACES, PE_MACHINES, ROOT, call_target, digest, read_images, require,
    symbol_bytes_macho, symbol_bytes_pe,
)

FUNCTION = "crypto_hkdf_expand"
IMAGE = "lean/Models/HKDFSHA256Image.lean"
PROFILE = "lean/Models/HKDFExpandProfiles.lean"


def layout(root, isa):
    source = (root / IMAGE).read_text()
    ns = re.search(rf"namespace {NAMESPACES[isa]}\n(.*?)\nend {NAMESPACES[isa]}\b", source, re.S)
    require(ns is not None, "missing HKDF expand ISA model")
    model = re.search(r"def expand : Crypto.HMACSHA256.Routine := ⟨(\d+), #\[(.*?)\]⟩", ns[1], re.S)
    require(model is not None, "missing HKDF expand model")
    text = bytes(int(byte, 16) for byte in model[2].split(","))
    profile = (root / PROFILE).read_text()
    prefix = {"arm64": "arm", "x86_64": "x86", "riscv64": "riscv"}[isa]
    sites = {}
    for helper, name in ((KEY, "Key"), (FINISH, "Finish")):
        match = re.search(rf"^def {prefix}{name}Call : Nat := (0x[0-9a-f]+)$", profile, re.M)
        require(match is not None, f"missing {prefix} expand {name} call site")
        sites[helper] = int(match[1], 16)
    suffix = b""
    if isa == "riscv64":
        match = re.search(r"^def riscvReturnFetchSuffix : Array UInt8 := #\[(.*?)\]$", profile, re.M)
        require(match is not None, "missing HKDF expand RV64 fetch suffix")
        suffix = bytes(int(byte, 16) for byte in match[1].split(","))
    return int(model[1]), text, sites, suffix


def expand_text(binary, isa, system, nm, size, suffix):
    if system == "linux":
        return read_images(binary, nm, MACHINES[isa], 0, 0, {FUNCTION: (FUNCTION, "T")},
                           extended={FUNCTION: (size, size + len(suffix))})[FUNCTION]
    if system == "windows":
        return symbol_bytes_pe(binary, PE_MACHINES[isa], size, nm, FUNCTION, symbol_kind="T")
    return symbol_bytes_macho(binary, isa, size, nm, "_" + FUNCTION, symbol_kind="T")


def verify_expand(isa, address, actual, base, offset, expected, sites, suffix, targets):
    require(address % 16 == 0, "HKDF expand entry alignment differs")
    require(address - base == offset, "HKDF expand placement differs")
    require(len(actual) == len(expected) + len(suffix), "HKDF expand mapped extent differs")
    for helper, site in sites.items():
        require(call_target(isa, actual, site, address) == targets[helper],
                f"HKDF expand call misses {helper}")
    require(actual[:len(expected)] == expected, "HKDF expand instructions differ")
    require(actual[len(expected):] == suffix, "HKDF expand RV64 fetch suffix differs")


def check(build, root=ROOT, *, nm="llvm-nm", linker="ld64.lld", mutations=False):
    records = check_entry(build, root, nm=nm, linker=linker, mutations=mutations)
    with TemporaryDirectory(prefix="hkdf-expand-images-") as temp:
        scratch = Path(temp)
        for name, record in records.items():
            system, isa, *features = name.split("-")
            variant = "-sha" if features else ""
            offset, expected, sites, suffix = layout(root, isa)
            directory = build / f"{system}-{isa}"
            if system == "macos":
                binary = scratch / name
                archive = directory / f"libasm-crypto{variant}.a"
                subprocess.run([linker, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                                "-no_uuid", "-e", "_" + HMAC, "-u", "_" + HMAC, "-o", binary, archive],
                               check=True, capture_output=True)
            else:
                ext = ".exe" if system == "windows" else ""
                binary = directory / f"runner{variant}{ext}"
            address, actual = expand_text(binary, isa, system, nm, len(expected), suffix)
            hmac = record["routines"][HMAC]
            base = hmac["entry_address"]
            targets = {helper: record["routines"][helper]["entry_address"] for helper in sites}
            verify_expand(isa, address, actual, base, offset, expected, sites, suffix, targets)
            record["routines"][FUNCTION] = {
                "entry_address": address,
                "image_sha256": digest(actual),
                "instruction_sha256": digest(expected),
                "fetch_suffix_bytes": len(suffix),
                "call_sites": {helper: address + site for helper, site in sites.items()},
                "call_targets": targets,
                "archive_entry": hmac["archive_entry"],
                "object_sha256": hmac["object_sha256"],
            }
            if not mutations:
                continue
            content = binary.read_bytes()
            start = content.find(actual)
            require(start >= 0 and content.find(actual, start + 1) < 0,
                    "linked HKDF expand text occurrence is ambiguous")
            operand = 1 if isa == "x86_64" else 2
            edits = [(0, "HKDF expand instructions differ")]
            edits.extend((site + operand, f"HKDF expand call misses {helper}") for helper, site in sites.items())
            if suffix:
                edits.append((len(expected), "HKDF expand RV64 fetch suffix differs"))
            for index, catch in edits:
                altered = scratch / f"{name}.expand-{index}"
                pos = start + index
                altered.write_bytes(content[:pos] + bytes([content[pos] ^ 1]) + content[pos + 1:])
                bad_address, bad_text = expand_text(altered, isa, system, nm, len(expected), suffix)
                try:
                    verify_expand(isa, bad_address, bad_text, base, offset, expected, sites, suffix, targets)
                except ValueError as error:
                    require(str(error) == catch, f"mutation rejected by the wrong gate: {error}")
                else:
                    raise ValueError(f"{name}: HKDF expand mutation at {index} was accepted")
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.root, mutations=args.mutations), indent=2, sort_keys=True))
