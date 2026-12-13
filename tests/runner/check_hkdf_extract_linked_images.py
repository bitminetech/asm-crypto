#!/usr/bin/env python3
"""Bind HKDF extract to the same linked HMAC entry, helpers and SHA-256."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_hmac_entry_linked_images import HMAC, check as check_entry
from check_hmac_key_linked_images import (
    MACHINES, NAMESPACES, PE_MACHINES, ROOT, call_target, digest, read_images, require,
    symbol_bytes_macho, symbol_bytes_pe,
)

FUNCTION = "crypto_hkdf_extract"
IMAGE = "lean/Models/HKDFSHA256Image.lean"
RV_PLACEMENT = "lean/Proofs/HKDFSHA256/RISCV64ExtractSailPlacement.lean"
CALL_SITES = {"arm64": 8, "riscv64": 4, "x86_64": 4}


def layout(root, isa):
    source = (root / IMAGE).read_text()
    namespace = re.search(rf"namespace {NAMESPACES[isa]}\n(.*?)\nend {NAMESPACES[isa]}\b", source, re.S)
    require(namespace is not None, "missing HKDF-extract ISA model")
    model = re.search(r"def extract : Crypto.HMACSHA256.Routine := ⟨(\d+), #\[(.*?)\]⟩", namespace[1], re.S)
    require(model is not None, "missing HKDF-extract model")
    text = bytes(int(byte, 16) for byte in model[2].split(","))
    suffix = b""
    if isa == "riscv64":
        placement = (root / RV_PLACEMENT).read_text()
        match = re.search(r"^def extractFetchSuffix : Array UInt8 := #\[(.*?)\]$", placement, re.M)
        require(match is not None, "missing RV64 HKDF-extract fetch suffix")
        suffix = bytes(int(byte, 16) for byte in match[1].split(","))
    return int(model[1]), text, suffix


def extract_text(binary, isa, system, nm, size, suffix):
    if system == "linux":
        return read_images(binary, nm, MACHINES[isa], 0, 0, {FUNCTION: (FUNCTION, "T")},
                           extended={FUNCTION: (size, size + len(suffix))})[FUNCTION]
    if system == "windows":
        return symbol_bytes_pe(binary, PE_MACHINES[isa], size, nm, FUNCTION, symbol_kind="T")
    return symbol_bytes_macho(binary, isa, size, nm, "_" + FUNCTION, symbol_kind="T")


def verify_extract(isa, address, actual, offset, expected, suffix, target):
    require(address % 16 == 0, "HKDF-extract entry alignment differs")
    require(len(actual) == len(expected) + len(suffix), "HKDF-extract mapped extent differs")
    require(call_target(isa, actual, CALL_SITES[isa], address) == target,
            "HKDF extract call misses checked HMAC entry")
    require(address - target == offset, "HKDF-extract placement differs")
    require(actual[:len(expected)] == expected, "HKDF-extract instructions differ")
    require(actual[len(expected):] == suffix, "HKDF-extract RV64 fetch suffix differs")


def check(build, root=ROOT, *, nm="llvm-nm", linker="ld64.lld", mutations=False):
    records = check_entry(build, root, nm=nm, linker=linker, mutations=mutations)
    with TemporaryDirectory(prefix="hkdf-extract-images-") as temp:
        scratch = Path(temp)
        for name, record in records.items():
            system, isa, *features = name.split("-")
            variant = "-sha" if features else ""
            offset, expected, suffix = layout(root, isa)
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
            address, actual = extract_text(binary, isa, system, nm, len(expected), suffix)
            hmac = record["routines"][HMAC]
            target = hmac["entry_address"]
            verify_extract(isa, address, actual, offset, expected, suffix, target)
            record["routines"][FUNCTION] = {
                "entry_address": address,
                "image_sha256": digest(actual),
                "instruction_sha256": digest(expected),
                "fetch_suffix_bytes": len(suffix),
                "call_site": address + CALL_SITES[isa],
                "call_target": target,
                "archive_entry": hmac["archive_entry"],
                "object_sha256": hmac["object_sha256"],
            }
            if mutations:
                content = binary.read_bytes()
                start = content.find(actual)
                require(start >= 0 and content.find(actual, start + 1) < 0,
                        "linked HKDF-extract text occurrence is ambiguous")
                operand = 1 if isa == "x86_64" else 2
                edits = [(0, "HKDF-extract instructions differ"),
                         (CALL_SITES[isa] + operand, "HKDF extract call misses checked HMAC entry")]
                if suffix:
                    edits.append((len(expected), "HKDF-extract RV64 fetch suffix differs"))
                for index, catch in edits:
                    altered = scratch / f"{name}.extract-{index}"
                    pos = start + index
                    altered.write_bytes(content[:pos] + bytes([content[pos] ^ 1]) + content[pos + 1:])
                    bad_address, bad_text = extract_text(altered, isa, system, nm, len(expected), suffix)
                    try:
                        verify_extract(isa, bad_address, bad_text, offset, expected, suffix, target)
                    except ValueError as error:
                        require(str(error) == catch, f"mutation rejected by the wrong gate: {error}")
                    else:
                        raise ValueError(f"{name}: HKDF extract mutation at {index} was accepted")
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.root, mutations=args.mutations), indent=2, sort_keys=True))
