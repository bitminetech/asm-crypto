#!/usr/bin/env python3
"""Bind the HMAC entry and both already-qualified helper images."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_hmac_finish_linked_images import FINISH, HMAC, extract, profile as finish_profile
from check_hmac_key_linked_images import (
    KEY, MACHINES, NAMESPACES, ROOT, call_target, digest, modeled,
    profile as key_profile, read_images, require,
)

ENTRY_MODEL = "lean/Models/HMACEntryProfiles.lean"


def layout(root, isa):
    source = (root / ENTRY_MODEL).read_text()
    prefix = {"arm64": "arm", "x86_64": "x86", "riscv64": "riscv"}[isa]
    sites = {}
    for helper, name in ((KEY, "Key"), (FINISH, "Finish")):
        match = re.search(rf"^def {prefix}{name}Call : Nat := (0x[0-9a-f]+)$", source, re.M)
        require(match is not None, f"missing {prefix} {name} call site")
        sites[helper] = int(match[1], 16)
    if isa != "riscv64":
        return sites, b""
    match = re.search(r"^def riscvReturnFetchSuffix : Array UInt8 := #\[(.*?)\]$", source, re.M)
    require(match is not None, "missing RV64 HMAC fetch suffix")
    return sites, bytes(int(value, 16) for value in match[1].split(","))


def entry_text(root, binary, isa, system, nm, size, suffix):
    if isa == "riscv64":
        return read_images(binary, nm, MACHINES[isa], 0, 0, {HMAC: (HMAC, "T")},
                           extended={HMAC: (size, size + len(suffix))})[HMAC]
    return extract(root, binary, isa, system, nm, len(modeled(root, isa, "finish")), b"")[HMAC]


def verify_entry(isa, entry, actual, expected, suffix, sites, targets):
    require(entry % 16 == 0, "HMAC entry alignment differs")
    require(len(actual) == len(expected) + len(suffix), "HMAC entry mapped extent differs")
    for helper, site in sites.items():
        require(call_target(isa, actual, site, entry) == targets[helper],
                f"HMAC entry call misses {helper}")
    require(actual[:len(expected)] == expected, "HMAC entry instructions differ")
    require(actual[len(expected):] == suffix, "HMAC entry RV64 fetch suffix differs")


def check(build, root=ROOT, *, nm="llvm-nm", linker="ld64.lld", mutations=False):
    profiles = {}
    with TemporaryDirectory(prefix="hmac-entry-images-") as temp:
        scratch = Path(temp)
        for isa in NAMESPACES:
            expected = modeled(root, isa, "entry")
            sites, suffix = layout(root, isa)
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
                    entry, actual = entry_text(root, binary, isa, system, nm, len(expected), suffix)
                    record = finish_profile(root, build, isa, system, variant, binary, nm)
                    key_record = key_profile(root, build, isa, system, variant, binary, nm)
                    key = key_record["routines"][KEY]
                    finish = record["routines"][FINISH]
                    require(key["call_target"] == finish["call_target"] ==
                            record["routines"]["crypto_sha256"]["entry_address"],
                            "HMAC helpers resolve different SHA-256 entries")
                    require((key["archive_entry"], key["object_sha256"]) ==
                            (finish["archive_entry"], finish["object_sha256"]),
                            "HMAC helpers come from different archive members")
                    targets = {KEY: key["entry_address"], FINISH: finish["entry_address"]}
                    verify_entry(isa, entry, actual, expected, suffix, sites, targets)
                    record["routines"][KEY] = key
                    record["routines"][HMAC] = {
                        "entry_address": entry,
                        "image_sha256": digest(actual),
                        "instruction_sha256": digest(expected),
                        "fetch_suffix_bytes": len(suffix),
                        "call_sites": {helper: entry + site for helper, site in sites.items()},
                        "call_targets": targets,
                        "archive_entry": finish["archive_entry"],
                        "object_sha256": finish["object_sha256"],
                    }
                    if mutations:
                        content = binary.read_bytes()
                        start = content.find(actual)
                        require(start >= 0 and content.find(actual, start + 1) < 0,
                                "linked HMAC entry text occurrence is ambiguous")
                        operand = 1 if isa == "x86_64" else 2
                        edits = [(0, "HMAC entry instructions differ")]
                        edits.extend((site + operand, f"HMAC entry call misses {helper}")
                                     for helper, site in sites.items())
                        if suffix:
                            edits.append((len(expected), "HMAC entry RV64 fetch suffix differs"))
                        for offset, reason in edits:
                            altered = scratch / f"{name}.entry-{offset}"
                            index = start + offset
                            altered.write_bytes(content[:index] + bytes([content[index] ^ 1]) +
                                                content[index + 1:])
                            bad_entry, bad_text = entry_text(
                                root, altered, isa, system, nm, len(expected), suffix)
                            try:
                                verify_entry(isa, bad_entry, bad_text, expected, suffix, sites, targets)
                            except ValueError as error:
                                require(str(error) == reason, f"mutation rejected by the wrong gate: {error}")
                            else:
                                raise ValueError(f"{name}: HMAC entry mutation at {offset} was accepted")
                    profiles[name] = record
    return profiles


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.root, mutations=args.mutations), indent=2, sort_keys=True))
