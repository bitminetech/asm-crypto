#!/usr/bin/env python3
"""Check the ABI entry and linked one-shot SHA-512 closure in every profile."""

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
from check_bls_fp_neg_linked_images import elf_executable_bytes
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_ed25519_public_key_linked_images import MACHINES, ROOT, expected_models
from check_hmac_linked_images import read_images
from check_sha512_linked_images import check_target
from check_x86_sha256_artifacts import archive_binding
from check_x25519_invert_linked_images import decode_call
from check_x25519_linked_images import direct_call

ENTRY = "crypto_ed25519_expand"
SHA = "crypto_sha512"
SHA_CALL_DELTAS = {
    ("x86_64", "unix"): -3664,
    ("x86_64", "windows"): 30768,
    ("x86_64", "windows-sha"): 30848,
    ("arm64", "unix"): -3184,
    ("arm64", "windows"): 24352,
    ("arm64", "windows-sha"): 24416,
    ("riscv64", "unix"): -3920,
}
PREFIX = {
    "x86_64": "X86Images",
    "arm64": "ARM64Images",
    "riscv64": "RISCV64Setup",
}


def image(root, isa, os_name, variant=""):
    instructions, suffix = expected_models(root, isa, os_name)[ENTRY]
    proof = (root / "lean/Proofs/Ed25519Expand" / f"{PREFIX[isa]}.lean").read_text()
    definition = proof.split("def expandImage", 1)[1].split("\ndef ", 1)[0]
    if os_name == "windows" and variant == "-sha":
        encoding = re.search(r"^def windowsShaCall : Array UInt8 := #\[([^\]]+)\]$", proof, re.M)
        require(encoding is not None, f"{isa}: missing accelerated Windows call parcel")
        instructions[21 if isa == "x86_64" else 23] = bytes(int(value, 16) for value in encoding[1].split(","))
    # The linked Windows branch encoding is already applied by expected_models.
    patches = re.findall(r"\.set (\d+) #\[([^\]]+)\]", definition)
    require(len(patches) == (2 if isa == "arm64" else 5), f"{isa}: missing local ABI parcels")
    for index, values in patches:
        index = int(index)
        replacement = bytes(int(value, 16) for value in values.split(","))
        require(len(replacement) == len(instructions[index]), f"{isa}: changed instruction extent")
        instructions[index] = replacement
    return instructions, suffix


def read_symbol(binary, isa, os_name, nm, name, size, kind):
    if os_name == "linux":
        address, code = read_images(binary, nm, MACHINES[isa], 0, 0,
                                    {name: (name, kind)}, extended={})[name]
        require(len(code) == size, f"{os_name}/{isa}: unexpected {name} symbol extent")
        return address, code
    if os_name == "macos":
        symbol = "_" + name if kind == "T" else name
        return symbol_bytes_macho(binary, isa, size, nm, symbol, symbol_kind=kind)
    return symbol_bytes_pe(binary, {"x86_64": 0x8664, "arm64": 0xAA64}[isa], size, nm, name,
                           symbol_kind=kind)


def check(build, nm="llvm-nm", root=ROOT, *, machlink="ld64.lld"):
    return {
        target: record for target, record in linked_profiles(build, nm, root, machlink)
    }


def linked_profiles(build, nm, root, machlink):
    profiles = (
        f"{os_name}-{isa}{variant}"
        for isa in MACHINES
        for os_name in (("linux",) if isa == "riscv64" else ("linux", "macos", "windows"))
        for variant in (("",) if isa == "riscv64" else ("", "-sha"))
    )
    with TemporaryDirectory() as scratch:
        for target in profiles:
            directory_name = target.removesuffix("-sha")
            os_name, isa = directory_name.split("-", 1)
            variant = "-sha" if target.endswith("-sha") else ""
            directory = build / directory_name
            archive = directory / f"libasm-crypto{variant}.a"
            binary = directory / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
            if os_name == "macos" and not binary.is_file():
                binary = Path(scratch) / target
                public = "_crypto_ed25519_public_key"
                subprocess.run(
                    [machlink, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                     "-no_uuid", "-e", public, "-u", public, "-o", binary, archive],
                    check=True, capture_output=True,
                )
            instructions, suffix = image(root, isa, os_name, variant)
            expected = b"".join(instructions)
            address, actual = read_symbol(binary, isa, os_name, nm, ENTRY, len(expected), "t")
            require(actual == expected, f"{target}: {ENTRY} differs from the Lean image")
            if suffix:
                require(elf_executable_bytes(binary, address + len(actual), len(suffix)) == suffix,
                        f"{target}: incorrect fetch continuation bytes")
            callee = check_target(
                binary, archive, isa, os_name, nm, root,
                member_bytes=(directory / "sha512.o").read_bytes(),
                final_constants=True, update_constants=True,
            )
            sha_row = callee["routines"][SHA]
            expected_sha = b"".join(expected_models(root, isa, os_name)[SHA][0])
            sha_address, sha_bytes = read_symbol(binary, isa, os_name, nm, SHA, len(expected_sha), "T")
            require(sha_bytes == expected_sha, f"{target}: Expand's linked SHA wrapper differs")
            calls = []
            offset = 0
            for instruction in instructions:
                if direct_call(instruction, isa):
                    calls.append((offset, address + decode_call(isa, actual, offset)))
                offset += len(instruction)
            wanted = {"x86_64": 84, "arm64": 92, "riscv64": 74}[isa]
            require(calls == [(wanted, sha_address)], f"{target}: incorrect SHA call target")
            profile = "windows" + variant if os_name == "windows" else "unix"
            require(sha_address - address == SHA_CALL_DELTAS[(isa, profile)],
                    f"{target}: incorrect model-relative SHA entry offset")
            member = subprocess.check_output(["llvm-ar", "p", archive, "ed25519.o"])
            require(member == (directory / "ed25519.o").read_bytes(),
                    f"{target}: archive member differs from the checked Ed25519 object")
            public = b"_crypto_ed25519_public_key" if os_name == "macos" else b"crypto_ed25519_public_key"
            packed = archive.read_bytes()
            yield target, {
                "archive_sha256": hashlib.sha256(packed).hexdigest(),
                "object_sha256": hashlib.sha256(member).hexdigest(),
                "archive_entry": archive_binding(os_name, packed, member, public, member_name="ed25519.o"),
                "linked_artifact_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
                "entry_address": address,
                "instruction_sha256": hashlib.sha256(actual).hexdigest(),
                "size": len(actual),
                "fetch_suffix": suffix.hex(),
                "sha512_offset": sha_address - address,
                "sha512_call_offset": wanted,
                "sha512_closure": sha_row,
            }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--machlink", default="ld64.lld")
    options = parser.parse_args()
    print(json.dumps(check(options.build, options.nm, machlink=options.machlink), indent=2, sort_keys=True))
