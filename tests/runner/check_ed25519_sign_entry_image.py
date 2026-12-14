#!/usr/bin/env python3
"""Check the signing ABI entry, its direct call edges, and its local literals."""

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
from check_ed25519_public_key_linked_images import constant_address, expected_constants
from check_ed25519_scalar_reduce_linked_images import modulus_record
from check_keccak_linked_images import sha256
from check_kzg_fr_inverse_linked_images import code_at
from check_x25519_add_linked_images import symbol
from check_x25519_invert_linked_images import decode_call
from check_x25519_linked_images import chunks, direct_call
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_ed25519_sign"
MEMBER = "ed25519.o"
CALLS = (
    "expand", "point_mul", "point_encode", "hash", "scalar_reduce",
    "point_mul", "point_encode", "hash", "scalar_reduce",
    "scalar_mul", "scalar_mul", "scalar_add",
)
SITES = {
    "x86_64": (33, 57, 75, 103, 124, 152, 170, 198, 219, 247, 276, 304),
    "arm64": (52, 68, 80, 100, 112, 128, 140, 160, 172, 192, 212, 232),
    "riscv64": (64, 80, 88, 102, 110, 126, 134, 148, 156, 168, 182, 196),
}
LITERALS = {
    "x86_64": ("X86Image", 23, (42, 137), (85, 180)),
    "arm64": ("ARM64Image", 40, (60, 120), (88, 148)),
    "riscv64": ("RISCV64Image", 52, (70, 116), ()),
}


def image(root, module):
    text = (root / "lean" / "Proofs" / "Ed25519Sign" / f"{module}.lean").read_text()
    suffix = re.search(r"^def fetchSuffix : Array UInt8 := #\[([^\]]+)\]$", text, re.M)
    return chunks(text, "image"), bytes(int(part, 16) for part in suffix[1].split(",")) if suffix else b""


def inspect(path, system, isa, nm, expected, suffix, modulus, base_point, sha_variant, *, qualified_layout=True, arm64_linked=None, x86_linked=None, riscv64_linked=None):
    entry, code = read_symbol(path, isa, system, nm, ENTRY, sum(map(len, expected)), "T")
    require(code == b"".join(expected), f"{path}: signing bytes differ from Lean")
    if suffix:
        require(code_at(path, system, isa, entry + len(code), len(suffix), ENTRY) == suffix,
                f"{path}: signing fetch suffix differs from Lean")
    callees = {name: symbol(path, nm, leaf=f"crypto_ed25519_{name}")[0] for name in set(CALLS)}
    sites = []
    offset = 0
    for parcel in expected:
        if direct_call(parcel, isa):
            sites.append(offset)
        offset += len(parcel)
    require(tuple(sites) == SITES[isa], f"{path}: signing call offsets differ")
    require(all(entry + decode_call(isa, code, site) == callees[name] for site, name in zip(sites, CALLS)),
            f"{path}: signing call targets differ from the linked child symbols")

    _, modulus_site, base_sites, count_sites = LITERALS[isa]
    modulus_addr = constant_address(isa, entry, code, modulus_site)
    base_addresses = [constant_address(isa, entry, code, site) for site in base_sites]
    base_addr, second_base = base_addresses
    require(base_addr == second_base, f"{path}: signing calls load different base points")
    if count_sites:
        count_addrs = [constant_address(isa, entry, code, site) for site in count_sites]
    else:
        offsets = [int.from_bytes(code[site:site + 4], "little") for site in (94, 140)]
        require(all(word & 0xfffff == 0x90593 for word in offsets),
                f"{path}: signing count address must use addi a1, s2")
        count_addrs = [modulus_addr + (word >> 20) for word in offsets]

    def literal(address, wanted):
        actual = code_at(path, system, isa, address, len(wanted), ENTRY)
        require(actual == wanted, f"{path}: signing literal differs at {address:#x}")
        return {"address": address, "sha256": sha256(actual)}

    report = {
        "artifact_sha256": sha256(path.read_bytes()),
        "entry_address": entry,
        "instruction_sha256": sha256(code),
        "fetch_suffix": suffix.hex(),
        "calls": [{"offset": site, "callee": f"crypto_ed25519_{name}", "address": callees[name]}
                  for site, name in zip(sites, CALLS)],
        "modulus": literal(modulus_addr, modulus),
        "base_point": literal(base_addr, base_point),
        "prefix_length_32": literal(count_addrs[0], (32).to_bytes(8, "little")),
        "prefix_length_64": literal(count_addrs[1], (64).to_bytes(8, "little")),
    }

    if isa in ("x86_64", "riscv64"):
        sha_addr, _ = read_symbol(path, isa, system, nm, "crypto_sha512", 76 if isa == "x86_64" else 86, "T")
        if isa == "riscv64":
            sha_delta = -4064
        elif system == "windows":
            sha_delta = 30720 if sha_variant else 30640
        else:
            sha_delta = -3792
        if qualified_layout:
            require(sha_addr == callees["hash"] + sha_delta,
                    f"{path}: signing SHA-512 displacement differs from Lean")
        report["sha512_from_hash"] = sha_addr - callees["hash"]

    if isa == "arm64":
        sha_addr, _ = read_symbol(path, isa, system, nm, "crypto_sha512", 108, "T")
        sha_delta = (24256 if sha_variant else 24192) if system == "windows" else -3344
        if qualified_layout:
            require(sha_addr == callees["hash"] + sha_delta,
                    f"{path}: signing SHA-512 displacement differs from Lean")
        padding_offsets = (108, 456, 460, 692, 696, 700, 1636)
        nop = bytes.fromhex("1f2003d5")
        report["sha512_from_hash"] = sha_addr - callees["hash"]
        report["sha512_platform_padding"] = [literal(sha_addr + offset, nop) for offset in padding_offsets]
    closure_by_isa = {"arm64": (arm64_linked, 40), "x86_64": (x86_linked, 32),
                      "riscv64": (riscv64_linked, 32)}
    linked, section_count = closure_by_isa.get(isa, (None, 0))
    if qualified_layout and linked is not None:
        profile = ("windowsSha" if sha_variant else "windowsBaseline") if system == "windows" else "unix"
        sections = linked[profile]
        require(len(sections) == section_count and len({item["label"] for item in sections}) == section_count,
                f"unexpected {isa} signer source sections")
        closure = {}
        for item in sections:
            offset = item["offset"]
            wanted = bytes(item["bytes"])
            record = {"offset": offset, "bytes": len(wanted), **literal(entry + offset, wanted)}
            fetch = item.get("fetchBytes", 0)
            if fetch:
                require(isa == "riscv64" and fetch == 2, f"unexpected {isa} fetch extension")
                address = entry + offset + len(wanted)
                value = code_at(path, system, isa, address, fetch, ENTRY)
                record["fetch_extension"] = {"address": address, "bytes_hex": value.hex(), "sha256": sha256(value)}
            closure[item["label"]] = record
        report[f"{isa}_child_closure"] = closure
    return report


def check(build, nm="llvm-nm", root=ROOT, *, arm64_linked=None, x86_linked=None, riscv64_linked=None):
    pool = modulus_record(root)
    base_point = expected_constants()["base_point"]
    report = {}
    with TemporaryDirectory(prefix="asm-ed25519-sign-entry-") as scratch:
        for isa, (module, *_sites) in LITERALS.items():
            expected, suffix = image(root, module)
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
                    artifacts = {"relink": inspect(probe, system, isa, nm, expected, suffix, pool, base_point,
                                                  bool(variant), qualified_layout=(system == "macos"),
                                                  arm64_linked=arm64_linked, x86_linked=x86_linked, riscv64_linked=riscv64_linked)}
                    if system != "macos":
                        runner = directory / f"runner{variant}{'.exe' if system == 'windows' else ''}"
                        artifacts["runner"] = inspect(runner, system, isa, nm, expected, suffix, pool, base_point, bool(variant),
                                                      arm64_linked=arm64_linked, x86_linked=x86_linked, riscv64_linked=riscv64_linked)
                    report[profile] = {
                        "archive_entry": archive_entry,
                        "archive_sha256": sha256(archive_bytes),
                        "object_sha256": sha256(member),
                        "artifacts": artifacts,
                    }
    require(len(report) == 13 and sum(key.endswith("-sha") for key in report) == 6,
            "signing needs seven baseline and six accelerated profiles")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--arm64-linked", type=Path,
                        help="exact link admission exported by Ed25519SignARM64Linked.lean")
    parser.add_argument("--x86-linked", type=Path,
                        help="exact link admission exported by Ed25519SignX86Linked.lean")
    parser.add_argument("--riscv64-linked", type=Path,
                        help="exact link admission exported by Ed25519SignRISCV64Linked.lean")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, args.root,
                           arm64_linked=json.loads(args.arm64_linked.read_text()) if args.arm64_linked else None,
                           x86_linked=json.loads(args.x86_linked.read_text()) if args.x86_linked else None,
                           riscv64_linked=json.loads(args.riscv64_linked.read_text()) if args.riscv64_linked else None),
                     indent=2, sort_keys=True))
