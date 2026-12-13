#!/usr/bin/env python3
"""Bind the exact common-ABI verifier entry, its linked calls and its literals."""

import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import relink
from check_ed25519_expand_linked_images import read_symbol
from check_ed25519_point_decode_linked_images import MODEL as DECODER_MODEL
from check_ed25519_point_decode_linked_images import capture as capture_decoder
from check_ed25519_point_decode_linked_images import linux_images as decoder_images
from check_ed25519_point_decode_linked_images import render as render_decoder
from check_ed25519_public_key_linked_images import constant_address, expected_constants
from check_ed25519_scalar_reduce_linked_images import modulus_record
from check_keccak_linked_images import sha256
from check_kzg_fr_inverse_linked_images import code_at
from check_x25519_add_linked_images import symbol
from check_x25519_invert_linked_images import decode_call
from check_x25519_linked_images import chunks, direct_call
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_ed25519_verify"
MEMBER = "ed25519.o"
CALLS = (
    "point_decode", "hash", "scalar_reduce", "point_mul", "point_mul",
    "fe_sub", "fe_sub", "point_add", "point_encode",
)
HASH_OFFSET = {"arm64": 576, "x86_64": 704, "riscv64": 640}
RV64_FETCH_SUFFIX = {
    "point_mul": "0100", "point_double": "0100", "point_encode_field_pow": "0100",
    "point_add_field_sub": "0100", "point_double_field_sub": "0100",
}
PROFILES = {
    "x86_64": ("X86Image", (0x24, 0xbc, 0xd1, 0xea, 0x103, 0x132, 0x168, 0x1a2, 0x1b3),
               0x38, 0xdb, 0xaa),
    "arm64": ("ARM64Image", (0x38, 0xa0, 0xac, 0xbc, 0xcc, 0xe8, 0x108, 0x128, 0x134),
              0x50, 0xb4, 0x94),
    "riscv64": ("RISCV64Image", (0x44, 0xda, 0xe2, 0xf4, 0xfe, 0x11a, 0x134, 0x14e, 0x156),
                0x4e, 0xea, 0xd2),
}


def image(root, module):
    source = (root / "lean" / "Proofs" / "Ed25519Verify" / f"{module}.lean").read_text()
    suffix = re.search(r"^def returnFetchSuffix : Array UInt8 := #\[([^\]]+)\]$", source, re.M)
    return chunks(source, "image"), bytes.fromhex(suffix[1].replace("0x", "").replace(",", "")) if suffix else b""


def inspect(path, system, isa, nm, expected, suffix, order, base_point, *,
            sha_variant=False, qualified_layout=True, decoder=None, children=None):
    entry, code = read_symbol(path, isa, system, nm, ENTRY, sum(map(len, expected)), "T")
    require(code == b"".join(expected), f"{path}: verifier bytes differ from Lean")
    _, sites, order_site, base_site, prefix_site = PROFILES[isa]
    if isa == "riscv64":
        return_offset = 0x1de
        require(code[return_offset:return_offset + 2] == bytes.fromhex("8280"),
                f"{path}: verifier return must use the modeled compressed instruction")
        require(code_at(path, system, isa, entry + return_offset + 2, len(suffix), ENTRY) == suffix,
                f"{path}: verifier RV64 return fetch suffix differs from Lean")
    offsets = []
    offset = 0
    for parcel in expected:
        if direct_call(parcel, isa):
            offsets.append(offset)
        offset += len(parcel)
    require(tuple(offsets) == sites, f"{path}: verifier call sites differ")
    callees = {name: symbol(path, nm, leaf=f"crypto_ed25519_{name}")[0]
               for name in dict.fromkeys(CALLS)}
    require(callees["hash"] - entry == HASH_OFFSET[isa], f"{path}: verifier hash placement differs")
    require(all(entry + decode_call(isa, code, site) == callees[name]
                for site, name in zip(sites, CALLS, strict=True)),
            f"{path}: verifier calls do not target the checked symbols")

    order_addr = constant_address(isa, entry, code, order_site)
    base_addr = constant_address(isa, entry, code, base_site)
    if isa == "riscv64":
        word = int.from_bytes(code[prefix_site:prefix_site + 4], "little")
        require(word & 0xfffff == 0xe0593, f"{path}: verifier prefix length must use addi a1, t3")
        prefix_addr = order_addr + (word >> 20)
    else:
        prefix_addr = constant_address(isa, entry, code, prefix_site)

    def literal(address, wanted):
        actual = code_at(path, system, isa, address, len(wanted), ENTRY)
        require(actual == wanted, f"{path}: verifier literal differs at {address:#x}")
        return {"address": address, "sha256": sha256(actual)}

    report = {
        "artifact_sha256": sha256(path.read_bytes()),
        "entry_address": entry,
        "instruction_sha256": sha256(code),
        "return_fetch_suffix": suffix.hex(),
        "calls": [{"offset": site, "callee": f"crypto_ed25519_{name}", "address": callees[name]}
                  for site, name in zip(sites, CALLS, strict=True)],
        "order": literal(order_addr, order),
        "base_point": literal(base_addr, base_point),
        "prefix_length_64": literal(prefix_addr, (64).to_bytes(8, "little")),
    }

    if decoder is not None:
        captured = capture_decoder(path, system, isa, nm, "llvm-objdump")
        require(captured == decoder, f"{path}: verifier decoder image differs from Lean")
        instructions, fetch, offsets = captured
        report["decoder"] = {"sha256": sha256(b"".join(instructions) + fetch), "offsets": offsets}

    if qualified_layout and children is not None:
        profile = ("windowsSha" if sha_variant else "windowsBaseline") if system == "windows" else "unix"
        length = next(len(section["bytes"]) for section in children[profile] if section["label"] == "sign")
        sign, _ = read_symbol(path, isa, system, nm, "crypto_ed25519_sign",
                              length - (2 if isa == "riscv64" else 0), "T")
        closure = {}
        for section in children[profile]:
            name = section["label"]
            if name in {"sign", "expand", "prefix_length_32"}:
                continue
            address = sign + section["offset"]
            called = {"point_add_field_sub": "fe_sub"}.get(name, name)
            if called in callees:
                require(address == callees[called], f"{path}: linked verifier child {name} differs")
            if name in {"base_point", "prefix_length_64"}:
                require(address == (base_addr if name == "base_point" else prefix_addr),
                        f"{path}: linked verifier literal placement differs")
            wanted = bytes(section["bytes"])
            record = {"offset": address - entry, "bytes": len(wanted), **literal(address, wanted)}
            fetch = section.get("fetchBytes", 0)
            if fetch:
                require(isa == "riscv64" and fetch == 2, f"{path}: unmodeled extra fetch width")
                at = address + len(wanted)
                actual = code_at(path, system, isa, at, fetch, ENTRY)
                require(actual.hex() == RV64_FETCH_SUFFIX.get(name, "1300"),
                        f"{path}: RV64 verifier child {name} fetch suffix differs")
                record["fetch_extension"] = {"address": at, "bytes_hex": actual.hex()}
            closure[name] = record
        report["child_closure"] = closure
    return report


def check(build, nm="llvm-nm", root=ROOT):
    order = modulus_record(root)
    base_point = expected_constants()["base_point"]
    report = {}
    decoders = decoder_images(build, nm, "llvm-objdump")
    require((root / DECODER_MODEL).read_text() == render_decoder(decoders),
            "verifier decoder model differs from the linked executables")
    with TemporaryDirectory(prefix="asm-ed25519-verify-entry-") as scratch:
        for isa, (module, *_sites) in PROFILES.items():
            expected, suffix = image(root, module)
            suffix_name = module.removesuffix("Image")
            children = json.loads((root / "tests" / "runner" / "lean" /
                                   f"Ed25519Sign{suffix_name}Linked.json").read_bytes())
            systems = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for system in systems:
                directory = build / f"{system}-{isa}"
                public = f"_{ENTRY}" if system == "macos" else ENTRY
                member = (directory / MEMBER).read_bytes()
                for variant in variants:
                    profile = directory.name + variant
                    archive = directory / f"libasm-crypto{variant}.a"
                    archive_bytes = archive.read_bytes()
                    archive_entry = archive_binding(system, archive_bytes, member, public.encode(), MEMBER)
                    probe = Path(scratch) / profile
                    relink(isa, system, archive, probe, public, "ld.lld", "lld-link", "ld64.lld")
                    options = {"sha_variant": bool(variant), "decoder": decoders[isa], "children": children}
                    artifacts = {"relink": inspect(probe, system, isa, nm, expected, suffix, order, base_point,
                                                  qualified_layout=(system == "macos"), **options)}
                    if system != "macos":
                        runner = directory / f"runner{variant}{'.exe' if system == 'windows' else ''}"
                        artifacts["runner"] = inspect(runner, system, isa, nm, expected, suffix, order, base_point,
                                                     **options)
                    report[profile] = {
                        "archive_entry": archive_entry,
                        "archive_sha256": sha256(archive_bytes),
                        "object_sha256": sha256(member),
                        "artifacts": artifacts,
                    }
    require(len(report) == 13, "verifier needs thirteen linked profiles")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build), indent=2, sort_keys=True))
