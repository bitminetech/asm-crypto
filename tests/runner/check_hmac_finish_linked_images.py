#!/usr/bin/env python3
"""Bind the HMAC finish helper and both SHA-256 calls in all linked profiles."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_hmac_key_linked_images import (
    MACHINES, NAMESPACES, PE_MACHINES, ROOT, archive_binding, call_target, check_target,
    digest, modeled, read_images, require, symbol_bytes_macho, symbol_bytes_pe,
)

FINISH = "crypto_hmac_finish"
HMAC = "crypto_hmac_sha256"
HKDF = "crypto_hkdf_expand"
CALLERS = {
    "arm64": {HMAC: 0x10c, HKDF: 0x18c},
    "x86_64": {HMAC: 0xf6, HKDF: 0x194},
    "riscv64": {HMAC: 0x10c, HKDF: 0x17e},
}
PROFILE_MODEL = "lean/Models/HMACFinishProfiles.lean"


def layout(root, isa, system, variant):
    source = (root / PROFILE_MODEL).read_text()
    prefix = {"arm64": "arm", "x86_64": "x86", "riscv64": "riscv"}[isa]
    sites = []
    for call in ("Inner", "Outer"):
        match = re.search(rf"^def {prefix}{call}Call : Nat := (0x[0-9a-f]+)$", source, re.M)
        require(match is not None, f"missing {prefix} {call} call site")
        sites.append(int(match[1], 0))
    if isa == "riscv64":
        sha = re.search(r"^def riscvSHAOffset : Int := (-?\d+)$", source, re.M)
        suffix = re.search(r"^def riscvReturnFetchSuffix : Array UInt8 := #\[(.*?)\]$", source, re.M)
        require(sha is not None and suffix is not None, "missing RV64 finish layout")
        return sites, int(sha[1]), bytes(int(field, 16) for field in suffix[1].split(","))
    cases = re.search(rf"^def {prefix}SHAOffset : System → Bool → Int\n((?:  \|[^\n]+\n)+)",
                      source, re.M)
    require(cases is not None, f"missing {prefix} finish placement")
    offset = re.search(rf"^  \| \.{system}, (?:{'true' if variant else 'false'}|_) => (-?\d+)$",
                       cases[1], re.M)
    require(offset is not None, f"missing {system}-{isa}{variant} finish placement")
    return sites, int(offset[1]), b""


def caller_extents(root, isa):
    image = (root / "lean/Models/HKDFSHA256Image.lean").read_text()
    namespace = re.search(rf"namespace {NAMESPACES[isa]}\n(.*?)\nend {NAMESPACES[isa]}\b", image, re.S)
    require(namespace is not None, "missing HKDF caller model")
    expand = re.search(r"def expand : Crypto.HMACSHA256.Routine := ⟨[+-]?\d+, #\[(.*?)\]⟩",
                       namespace[1], re.S)
    require(expand is not None, "missing HKDF-expand caller image")
    return {HMAC: len(modeled(root, isa, "entry")), HKDF: len(expand[1].split(","))}


def extract(root, binary, isa, system, nm, length, suffix):
    caller_sizes = caller_extents(root, isa)
    if system == "linux":
        symbols = {name: (name, "T") for name in caller_sizes}
        symbols[FINISH] = (FINISH, "t")
        regions = {FINISH: (length, length + len(suffix))} if suffix else {}
        return read_images(binary, nm, MACHINES[isa], 0, 0, symbols, extended=regions)
    if system == "windows":
        def read(symbol, count, kind):
            return symbol_bytes_pe(binary, PE_MACHINES[isa], count, nm, symbol, symbol_kind=kind)
    else:
        def read(symbol, count, kind):
            return symbol_bytes_macho(binary, isa, count, nm, "_" + symbol if kind == "T" else symbol,
                                      symbol_kind=kind)
    return {
        FINISH: read(FINISH, length, "t"),
        **{caller: read(caller, size, "T") for caller, size in caller_sizes.items()},
    }


def profile(root, build, isa, system, variant, binary, nm, mutations=None):
    directory = build / f"{system}-{isa}"
    modeled_text = modeled(root, isa, "finish")
    sites, displacement, suffix = layout(root, isa, system, variant)
    linked = check_target(directory, binary, system, isa, variant, root, nm)
    sha = linked["routines"]["crypto_sha256"]["entry_address"]
    images = extract(root, binary, isa, system, nm, len(modeled_text), suffix)
    entry, actual = images[FINISH]
    require(entry % 16 == 0, "HMAC finish entry alignment differs")
    require(sha - entry == displacement, "HMAC finish SHA-256 placement differs")
    require(len(actual) == len(modeled_text) + len(suffix), "HMAC finish mapped extent differs")
    width = 5 if isa == "x86_64" else 4
    patched = bytearray(actual)
    for name, site in zip(("inner", "outer"), sites):
        require(call_target(isa, actual, site, entry) == sha,
                f"HMAC finish {name} call misses the checked SHA-256 entry")
        patched[site:site + width] = modeled_text[site:site + width]
    require(patched == modeled_text + suffix, "HMAC finish instructions or RV64 fetch suffix differ")
    for caller, offset in CALLERS[isa].items():
        pc, text = images[caller]
        require(call_target(isa, text, offset, pc) == entry, f"{caller} does not call the checked HMAC finish")
    archive = (directory / f"libasm-crypto{variant}.a").read_bytes()
    obj = (directory / "hmac.o").read_bytes()
    member = archive_binding(system, archive, obj, ("_" + HMAC if system == "macos" else HMAC).encode(), "hmac.o")
    linked["routines"][FINISH] = {
        "entry_address": entry,
        "image_sha256": digest(actual),
        "instruction_sha256": digest(actual[:len(modeled_text)]),
        "sha_entry_relative": displacement,
        "call_sites": [entry + site for site in sites],
        "call_target": sha,
        "caller_sites": {caller: images[caller][0] + site for caller, site in CALLERS[isa].items()},
        "archive_entry": member,
        "object_sha256": digest(obj),
        "fetch_suffix_bytes": len(suffix),
    }
    if mutations is not None:
        content = binary.read_bytes()

        def file_offset(text):
            place = content.find(text)
            require(place >= 0 and content.find(text, place + 1) < 0, "linked text occurrence is ambiguous")
            return place

        start = file_offset(actual)
        operand = 1 if isa == "x86_64" else 2
        edits = [(start, "HMAC finish instructions or RV64 fetch suffix differ")]
        for name, site in zip(("inner", "outer"), sites):
            edits.append((start + site + operand, f"HMAC finish {name} call misses the checked SHA-256 entry"))
        for caller, offset in CALLERS[isa].items():
            edits.append((file_offset(images[caller][1]) + offset + operand,
                          f"{caller} does not call the checked HMAC finish"))
        if suffix:
            edits.append((start + len(modeled_text), "HMAC finish instructions or RV64 fetch suffix differ"))
        for index, expected in edits:
            altered = mutations / f"{binary.name}.finish-{index}"
            altered.write_bytes(content[:index] + bytes([content[index] ^ 1]) + content[index + 1:])
            try:
                profile(root, build, isa, system, variant, altered, nm)
            except ValueError as error:
                require(str(error) == expected, f"mutation rejected by the wrong gate: {error}")
            else:
                raise ValueError(f"{binary}: HMAC finish mutation at {index} was accepted")
    return linked


def check(build, root=ROOT, *, nm="llvm-nm", linker="ld64.lld", mutations=False):
    profiles = {}
    with TemporaryDirectory(prefix="hmac-finish-images-") as temp:
        scratch = Path(temp)
        for isa in NAMESPACES:
            systems = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for system in systems:
                target = f"{system}-{isa}"
                directory = build / target
                for variant in variants:
                    name = target + variant
                    if system == "macos":
                        binary = scratch / name
                        archive = directory / f"libasm-crypto{variant}.a"
                        subprocess.run([linker, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                                        "-no_uuid", "-e", "_" + HMAC, "-u", "_" + HMAC, "-o", binary, archive],
                                       check=True, capture_output=True)
                    else:
                        ext = ".exe" if system == "windows" else ""
                        binary = directory / f"runner{variant}{ext}"
                    profiles[name] = profile(root, build, isa, system, variant, binary, nm,
                                             mutations=scratch if mutations else None)
    return profiles


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.root, mutations=args.mutations), indent=2, sort_keys=True))
