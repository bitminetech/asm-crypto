#!/usr/bin/env python3
"""Bind the input-first Fr power function and its two calls to the checked Fr multiply."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_kzg_fr_from_digest_linked_images import check_callee, r2_bytes
from check_kzg_fr_inverse_linked_images import (
    MULTIPLY, ONE, POWER, PUBLIC, call_target, code_at, digest, find_local, link_command,
    literal_pointer, rv_provenance,
)
import check_kzg_fr_mul_linked_images as fr
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgFrPowImage.lean"
# Prefix, linked function size, Montgomery one load, square and multiply call offsets.
LAYOUT = {
    "arm64": ("arm64", 0x104, 0x40, 0x88, 0xA8),
    "x86_64": ("x86", 0x14B, 0x54, 0xAE, 0xD7),
    "riscv64": ("riscv", 0x106, 0x3A, 0x86, 0xA8),
}
RV_BRANCHES = {
    0x74: "R_RISCV_BRANCH", 0x7A: "R_RISCV_BRANCH", 0x7E: "R_RISCV_RVC_JUMP",
    0xA2: "R_RISCV_BRANCH", 0xB4: "R_RISCV_RVC_JUMP", 0xD2: "R_RISCV_BRANCH",
}


def linked(path, os_name, isa, nm, child):
    _, size, literal, square, multiply = LAYOUT[isa]
    entry = find_local(path, POWER, nm, size if os_name == "linux" else None)
    code = code_at(path, os_name, isa, entry, size, POWER)
    callee = find_local(path, MULTIPLY, nm)
    for site in (square, multiply):
        require(call_target(code, entry, site, isa) == callee,
                f"{path}: FrPow call must target the exact checked FrMul")
    check_callee(path, os_name, isa, callee, child)
    one = literal_pointer(code, entry, literal, isa, inverse=False)
    require(one == callee + child[1] + 40, f"{path}: one does not use the FrMul constant record")
    require(r2_bytes(path, os_name, isa, one) == ONE, f"{path}: incorrect Montgomery one")
    return entry, code, callee - entry, one - entry


def object_provenance(obj, os_name, isa, code, nm, objdump):
    _, size, literal, square, multiply = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    text = bytes(object_text(objdump, obj, section))
    record = text.find(fr.CONSTANT)
    require(record >= 0 and record == text.rfind(fr.CONSTANT), f"{obj}: ambiguous Fr scalar record")
    require(text[record + 40:record + 72] == ONE, f"{obj}: incorrect Montgomery one")
    raw_size = size + (8 if isa == "riscv64" else 0)
    origin = find_local(obj, POWER, nm, raw_size if os_name == "linux" else None)
    raw = text[origin:origin + raw_size]
    relocs = fr.relocs_at(obj, origin, raw_size, section, objdump)
    calls = [(square, MULTIPLY), (multiply, MULTIPLY)]
    if isa == "riscv64":
        symbols = {}
        for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines():
            columns = line.split()
            if len(columns) == 3 and re.fullmatch(r"[0-9a-fA-F]+", columns[0]):
                symbols[columns[-1]] = int(columns[0], 16)
        rv_provenance(obj, POWER, code, raw, origin, literal, calls, symbols, relocs, record,
                      False, branch_sites=RV_BRANCHES)
        return
    normalized = bytearray(code)
    expected = []
    branch = {
        ("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
        ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
        ("macos", "x86_64"): "X86_64_RELOC_BRANCH",
    }.get((os_name, isa))
    for site, callee in calls:
        if branch:
            expected.append((site + (isa == "x86_64"), branch, callee))
            placeholder = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
            require(raw[site:site + len(placeholder)] == placeholder, f"{obj}: incorrect call placeholder")
            normalized[site:site + len(placeholder)] = placeholder
        else:
            require(call_target(raw, origin, site, isa) == find_local(obj, callee, nm),
                    f"{obj}: incorrect resolved FrMul object call")
    if os_name == "macos" and isa == "x86_64":
        expected.append((literal + 3, "X86_64_RELOC_SIGNED", "_" + PUBLIC))
        normalized[literal + 3:literal + 7] = raw[literal + 3:literal + 7]
    else:
        require(literal_pointer(raw, origin, literal, isa, inverse=False) == record + 40,
                f"{obj}: incorrect resolved Montgomery one")
    require(sorted(relocs) == sorted(expected), f"{obj}: unexpected {POWER} relocations")
    require(raw == normalized, f"{obj}: code differs outside checked relocation sites")


def verify(build, nm, objdump, lld, lld_link, ld64):
    child_receipts, children = fr.verify(build, nm, objdump, lld, lld_link, ld64)
    receipts, models = {}, {}
    with TemporaryDirectory(prefix="fr-pow-linked-") as directory:
        for target, child_receipt in child_receipts.items():
            os_name, isa = target.removesuffix("-sha").split("-", 1)
            variant = "-sha" if target.endswith("-sha") else ""
            member_name = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
            folder = build / f"{os_name}-{isa}"
            obj = folder / member_name
            archive = folder / f"libasm-crypto{variant}.a"
            standalone, packed = obj.read_bytes(), archive.read_bytes()
            public = "_" + PUBLIC if os_name == "macos" else PUBLIC
            archive_entry = archive_binding(os_name, packed, standalone, public.encode(), member_name)
            probe = Path(directory) / target
            tool = {"linux": lld, "windows": lld_link, "macos": ld64}[os_name]
            subprocess.run(link_command(tool, os_name, isa, public, probe, archive), check=True)
            entry, code, delta, one = linked(probe, os_name, isa, nm, children[isa])
            object_provenance(obj, os_name, isa, code, nm, objdump)
            model = (fr.chunks(probe, entry, code, isa, objdump), delta, one)
            require(models.setdefault(isa, model) == model, f"{target}: FrPow image differs within ISA")
            runner = folder / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
            record = {
                "archive_member_entry": archive_entry, "object_sha256": digest(standalone),
                "archive_sha256": digest(packed), "relink_sha256": digest(probe.read_bytes()),
                "instruction_sha256": digest(code), "callee_delta": delta, "one_delta": one,
                "one_sha256": digest(ONE), "callee_receipt": child_receipt,
            }
            if isa == "riscv64":
                record["relink_return_fetch_suffix"] = fr.elf_executable_bytes(probe, entry + len(code), 2).hex()
            if os_name != "macos":
                actual, *rest = linked(runner, os_name, isa, nm, children[isa])
                require(tuple(rest) == (code, delta, one), f"{target}: runner differs from relink")
                record["runner_sha256"] = digest(runner.read_bytes())
                if isa == "riscv64":
                    record["runner_return_fetch_suffix"] = fr.elf_executable_bytes(runner, actual + len(code), 2).hex()
            receipts[target] = record
    return receipts, models, children


def image_source(models):
    source = ["namespace Crypto.Kzg.FrPow"]
    for isa, (prefix, _, _, square, multiply) in LAYOUT.items():
        instructions, delta, one = models[isa]
        source += ["", f"def {prefix}MultiplyDelta : Int := {delta}",
                   f"def {prefix}OneOffset : Nat := {one}",
                   f"def {prefix}SquareCall : Nat := {square}",
                   f"def {prefix}MultiplyCall : Nat := {multiply}",
                   f"def {prefix}Instructions : List (Array UInt8) := ["]
        source += [",\n".join("  #[" + ", ".join(f"0x{b:02x}" for b in op) + "]" for op in instructions), "]"]
    return "\n".join(source + ["", "end Crypto.Kzg.FrPow", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    receipts, models, children = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / fr.IMAGE).read_text() == fr.image_source(children), "FrMul checked image differs")
    require((root / IMAGE).read_text() == image_source(models), "FrPow checked image differs")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image:
        receipts, models, _ = verify(options.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        options.derive_image.write_text(image_source(models))
    else:
        receipts = check(options.build, "llvm-nm", ROOT)
    print(json.dumps(receipts, sort_keys=True, indent=2))
