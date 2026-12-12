#!/usr/bin/env python3
"""Check the public Ed25519 entry and its dispatch into the linked helper closure."""

import argparse
import json
import re
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import relink
from check_bls_fp_sub_linked_images import chunks as disassemble
from check_ed25519_expand_linked_images import check as check_expand, read_symbol
from check_ed25519_fe_pow_linked_images import call_targets
from check_ed25519_public_key_linked_images import constant_address, expected_constants
from check_keccak_linked_images import sha256
from check_kzg_fr_inverse_linked_images import code_at
from check_x25519_add_linked_images import symbol
from check_x25519_linked_images import chunks, namespace
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_ed25519_public_key"
MEMBER = "ed25519.o"
CHILDREN = tuple("crypto_ed25519_" + name for name in ("expand", "point_mul", "point_encode"))
MODEL = "lean/Models/Ed25519PublicKeyEntryImage.lean"
LAYOUT = {
    "x86_64": ("X86_64", 89, 36, 7352),
    "arm64": ("ARM64", 112, 52, 6160),
    "riscv64": ("RISCV64", 94, 40, 6448),
}


def capture(path, os_name, isa, nm, objdump):
    _, size, literal_site, literal_offset = LAYOUT[isa]
    address, raw = read_symbol(path, isa, os_name, nm, ENTRY, size, "T")
    instructions = disassemble(path, address, raw, isa, objdump)
    children = {name: symbol(path, nm, leaf=name)[0] for name in CHILDREN}
    require(call_targets(isa, address, instructions) == list(children.values()),
            f"{path}: incorrect {ENTRY} call targets")
    literal = constant_address(isa, address, raw, literal_site)
    require(literal - address == literal_offset, f"{path}: incorrect base point displacement")
    point = code_at(path, os_name, isa, literal, 128, ENTRY)
    require(point == expected_constants()["base_point"], f"{path}: incorrect RFC 8032 base point")
    suffix = code_at(path, os_name, isa, address + size, 2, ENTRY) if isa == "riscv64" else b""
    return instructions, suffix, {name: target - address for name, target in children.items()}, point


def check_entry(build, nm="llvm-nm", root=ROOT, *, objdump="llvm-objdump", lld="ld.lld",
                lld_link="lld-link", ld64="ld64.lld"):
    source = (root / MODEL).read_text()
    literal = re.search(r"^def basePointLiteral : Array UInt8 := #\[([^\]]+)\]$", source, re.M)
    require(literal is not None, "missing public-key base point literal")
    expected_point = bytes(int(word, 16) for word in literal[1].split(","))
    suffix = re.search(r"^def fetchSuffix : Array UInt8 := #\[([^\]]+)\]$", source, re.M)
    require(suffix is not None, "missing public-key RISC-V fetch continuation")
    expected_suffix = bytes(int(word, 16) for word in suffix[1].split(","))
    records = {}
    with TemporaryDirectory(prefix="asm-ed25519-public-key-") as work:
        for isa, (arch, size, _, point_offset) in LAYOUT.items():
            expected = chunks(namespace(source, arch), "instructions")
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                directory = build / f"{os_name}-{isa}"
                member = directory.joinpath(MEMBER).read_bytes()
                export = ("_" if os_name == "macos" else "") + ENTRY
                for variant in ("",) if isa == "riscv64" else ("", "-sha"):
                    profile = f"{os_name}-{isa}{variant}"
                    archive = directory / f"libasm-crypto{variant}.a"
                    packed = archive.read_bytes()
                    binding = archive_binding(os_name, packed, member, export.encode(), MEMBER)
                    probe = Path(work) / profile
                    relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                    linked = capture(probe, os_name, isa, nm, objdump)
                    instructions, suffix, children, point = linked
                    require(instructions == expected, f"{profile}: incorrect public-key Lean entry image")
                    require(point == expected_point, f"{profile}: incorrect Lean base point literal")
                    require(suffix == (expected_suffix if isa == "riscv64" else b""),
                            f"{profile}: incorrect public-key fetch continuation")
                    runner = directory / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
                    artifact = probe if os_name == "macos" and not runner.is_file() else runner
                    require(capture(artifact, os_name, isa, nm, objdump) == linked,
                            f"{profile}: runner differs from the independently linked public-key entry")
                    records[profile] = {
                        "archive_sha256": sha256(packed),
                        "object_sha256": sha256(member),
                        "archive_entry": binding,
                        "relink_sha256": sha256(probe.read_bytes()),
                        "linked_artifact_sha256": sha256(artifact.read_bytes()),
                        "size": size,
                        "instruction_sha256": sha256(b"".join(instructions)),
                        "fetch_suffix": suffix.hex(),
                        "child_offsets": children,
                        "base_point": {"offset": point_offset, "sha256": sha256(point)},
                    }
    return records


def check(build, nm="llvm-nm", root=ROOT, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld"):
    from check_ed25519_point_encode_linked_images import check as check_encode
    from check_ed25519_point_mul_linked_images import check as check_mul

    linker_options = {"objdump": objdump, "lld": lld, "lld_link": lld_link, "ld64": ld64}
    records = check_entry(build, nm, root, **linker_options)
    children = {
        CHILDREN[0]: check_expand(build, nm, root, machlink=ld64),
        CHILDREN[1]: check_mul(build, nm, root, **linker_options),
        CHILDREN[2]: check_encode(build, nm, root, **linker_options),
    }
    for name, evidence in children.items():
        require(evidence.keys() == records.keys(), f"{name}: incomplete public-key linked profiles")
        for profile, child in evidence.items():
            entry = records[profile]
            for field in ("archive_sha256", "object_sha256", "archive_entry"):
                require(child[field] == entry[field], f"{profile}: {name} disagrees on {field}")
            entry.setdefault("child_evidence", {})[name] = child
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--children", action="store_true")
    args = parser.parse_args()
    run = check if args.children else check_entry
    print(json.dumps(run(args.build), indent=2, sort_keys=True))
