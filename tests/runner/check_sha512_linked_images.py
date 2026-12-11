#!/usr/bin/env python3
"""Bind the full one-shot SHA-512 instruction/call/constant closure."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import archive_object, require
from check_bls_fp_neg_linked_images import elf_executable_bytes
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_ed25519_public_key_linked_images import (
    CONSTANT_SITES, MACHINES, constant_address, expected_constants, expected_models,
)
from check_hmac_linked_images import read_images
from check_x25519_invert_linked_images import decode_call
from check_x25519_linked_images import direct_call
from check_x86_sha256_artifacts import archive_binding

ENTRY = "crypto_sha512"
SUFFIXES = ("", "_init", "_update", "_final", "_blocks")
OFFSETS = {
    "x86_64": (0, 80, 176, 496, 784),
    "arm64": (0, 112, 160, 464, 704),
    "riscv64": (0, 96, 176, 464, 784),
}
POOLS = {
    "x86_64": (1920, 2560),
    "arm64": (1640, 2280),
    "riscv64": (2328, 2968),
}
ROOT = Path(__file__).resolve().parents[2]


def sha(value):
    return hashlib.sha256(value).hexdigest()


def check_target(binary, archive_path, isa, os_name, nm, root, *, member_bytes=None, final_constants=False, update_constants=False):
    routines = {ENTRY + suffix: "t" if suffix == "_blocks" else "T" for suffix in SUFFIXES}
    native = {name: f"_{name}" if os_name == "macos" and kind == "T" else name for name, kind in routines.items()}
    models = expected_models(root, isa, os_name)
    if os_name == "linux":
        images = read_images(binary, nm, MACHINES[isa], 0, 0,
                             {name: (native[name], kind) for name, kind in routines.items()}, extended={})

        def mapped(address, size):
            return elf_executable_bytes(binary, address, size)
    else:
        def symbol(name, size):
            if os_name == "macos":
                return symbol_bytes_macho(binary, isa, size, nm, native[name], symbol_kind=routines[name])
            machine = {"x86_64": 0x8664, "arm64": 0xAA64}[isa]
            return symbol_bytes_pe(binary, machine, size, nm, native[name], symbol_kind=routines[name])

        images = {name: symbol(name, sum(map(len, models[name][0]))) for name in routines}

        def mapped(address, size):
            anchor = ENTRY + "_blocks"
            delta = address - images[anchor][0]
            require(delta >= 0, f"{isa}: SHA-512 literals precede the compressor")
            return symbol(anchor, delta + size)[1][delta:]

    base = images[ENTRY][0]
    symbols_at = {address: name for name, (address, _) in images.items()}
    observed = {}
    for suffix, displacement in zip(SUFFIXES, OFFSETS[isa], strict=True):
        name = ENTRY + suffix
        address, code = images[name]
        instructions, following = models[name]
        require(address == base + displacement and code == b"".join(instructions),
                f"{os_name}/{isa}: {name} differs from Lean")
        if following:
            require(mapped(address + len(code), len(following)) == following,
                    f"{os_name}/{isa}: wrong {name} fetch continuation")
        calls = {}
        offset = 0
        for instruction in instructions:
            if direct_call(instruction, isa):
                target = address + decode_call(isa, code, offset)
                require(target in symbols_at, f"{name}: call at {offset:#x} escapes SHA-512")
                calls[offset] = symbols_at[target]
            offset += len(instruction)
        observed[name] = {"entry_address": address, "instruction_sha256": sha(code),
                          "fetch_suffix": following.hex(), "calls": calls}

    expected_calls = {
        ENTRY: [ENTRY + "_init", ENTRY + "_update", ENTRY + "_final"],
        ENTRY + "_update": [ENTRY + "_blocks"] * 3,
        ENTRY + "_final": [ENTRY + "_blocks"] * 2,
    }
    for name, data in observed.items():
        require(list(data["calls"].values()) == expected_calls.get(name, []), f"{name}: wrong call closure")

    constants = expected_constants()
    literal_pools = {}
    for label, displacement in zip(("round_constants", "initial_hash"), POOLS[isa], strict=True):
        name, sites = CONSTANT_SITES[label]
        start, code = images[name]
        at = sites[list(MACHINES).index(isa)]
        address = constant_address(isa, start, code, at)
        value = mapped(address, len(constants[label]))
        require(address == base + displacement and value == constants[label],
                f"{os_name}/{isa}: {label} differs from FIPS 180-4")
        literal_pools[label] = {"entry_offset": displacement, "sha256": sha(value)}

    archive = archive_path.read_bytes()
    member = archive_object(archive, "sha512.o") if member_bytes is None else member_bytes
    if isa == "arm64":
        literal_displacements = []
        if final_constants:
            literal_displacements.append(("_final", "final_block_count", (100, 160), 1880))
        if update_constants:
            literal_displacements.append(("_update", "update_block_count", (132, 284), 2184))
        for routine, label, sites, expected in literal_displacements:
            address, code = images[ENTRY + routine]
            for offset in sites:
                encoding = int.from_bytes(code[offset:offset + 4], "little")
                require(encoding & 0x9F00001F == 0x10000002,
                        f"{routine}: expected block-count ADR to x2")
                immediate = (((encoding >> 5) & 0x7FFFF) << 2) | ((encoding >> 29) & 3)
                displacement = immediate - (1 << 21) if immediate & (1 << 20) else immediate
                require(offset + displacement == expected,
                        f"{routine}: incorrect block-count literal address")
            one = mapped(address + expected, 8)
            require(one == b"\x01" + bytes(7), f"{routine}: linked block-count literal differs")
            literal_pools[label] = {"entry_offset": expected, "sha256": sha(one)}
    binding = archive_binding(os_name, archive, member, native[ENTRY].encode(), member_name="sha512.o")
    return {
        "archive_sha256": sha(archive),
        "linked_artifact_sha256": sha(binary.read_bytes()),
        "routines": {ENTRY: {
            **observed[ENTRY], "archive_entry": binding, "object_sha256": sha(member),
            "callee_images": {name: data for name, data in observed.items() if name != ENTRY},
            "literal_pools": literal_pools,
        }},
    }


def check(build, nm, root=ROOT, *, linker="ld64.lld"):
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in MACHINES:
            operating_systems = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for os_name in operating_systems:
                target = f"{os_name}-{isa}"
                directory = build / target
                archive = directory / "libasm-crypto.a"
                binary = directory / ("runner.exe" if os_name == "windows" else "runner")
                if os_name == "macos" and not binary.is_file():
                    binary = Path(scratch) / target
                    public = f"_{ENTRY}"
                    subprocess.run([
                        linker, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                        "-no_uuid", "-e", public, "-u", public, "-o", binary, archive,
                    ], check=True, capture_output=True)
                report[target] = check_target(binary, archive, isa, os_name, nm, root)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--linker", default="ld64.lld")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, args.root, linker=args.linker), indent=2, sort_keys=True))
