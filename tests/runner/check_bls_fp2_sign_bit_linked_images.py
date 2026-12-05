#!/usr/bin/env python3
"""Bind both sign calls and the coefficient selection in the BLS12-381 Fp2 sign routine."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_sign_bit_linked_images as sign
from check_arm64_artifacts import require

BINDER = sign.BINDER
LINKED = sign.LINKED
MUL = sign.mul
ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp2_sign_bit"
IMAGE = "lean/Models/BlsFp2SignBitImage.lean"
SIZES = {"arm64": 0xA8, "x86_64": 0x7F, "riscv64": 0x8A}


def inspect(path, os_name, isa, parents, nm, objdump):
    entry, raw = LINKED.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = MUL.chunks(path, entry, raw, isa, objdump)
    child, child_bytes = LINKED.region(os_name, path, isa, sign.LEAF, sign.SIZES[isa], nm)
    expected, canonical, product = parents
    require(child_bytes == b"".join(expected[0]), f"{path}: field sign image differs")
    require(sign.inspect(path, os_name, isa, canonical, product, nm, objdump) == expected,
            f"{path}: field sign call or modulus differs")
    calls = sign.square.calls(code, entry, isa)
    require(len(calls) == 2 and all(target == child for _, target in calls),
            f"{path}: expected two calls to the proved field sign")
    if isa == "riscv64":
        MUL.elf_executable_bytes(path, entry + len(raw), 2)
    return code, [offset for offset, _ in calls], child - entry


def object_provenance(obj, os_name, isa, model, nm, objdump):
    code, sites, _ = model
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    size = SIZES[isa] + (8 if isa == "riscv64" else 0)
    raw = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + size]
    linked = bytearray(b"".join(code))
    expected = []
    for index, site in reversed(list(enumerate(sites))):
        if isa == "riscv64":
            offset = site + 4 * index
            expected += [(offset, "R_RISCV_CALL_PLT", sign.LEAF), (offset, "R_RISCV_RELAX", "*ABS*")]
            linked[site:site + 4] = bytes.fromhex("97000000e7800000")
        elif isa == "arm64" and os_name == "windows":
            expected.append((site, "IMAGE_REL_ARM64_BRANCH26", sign.LEAF))
            linked[site:site + 4] = bytes.fromhex("00000094")
        elif isa == "x86_64" and os_name in ("macos", "windows"):
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected.append((site + 1, kind, sign.LEAF))
            linked[site + 1:site + 5] = bytes(4)
    relocations = MUL.relocs_at(obj, entry, size, section, objdump)
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected coefficient sign relocations")
    require(raw == bytes(linked), f"{obj}: coefficient sign bytes differ outside checked call relocations")


def image_source(models):
    source = ["namespace Crypto.BlsFp2SignBit"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, delta = models[isa]
        source.extend(["", f"def {name}CallOffsets : List Nat := {sites}", f"def {name}SignDelta : Int := {delta}",
                       f"def {name}Instructions : List (Array UInt8) := ["])
        chunks = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]" for insn in code]
        source.extend([",\n".join(chunks), "]"])
    return "\n".join(source + ["", "end Crypto.BlsFp2SignBit", ""])


def verify(build, nm, objdump, lld, lld_link, ld64):
    ancestors, signs, canonicals, products = sign.verify(build, nm, objdump, lld, lld_link, ld64)
    report, models = {}, {}
    with TemporaryDirectory() as scratch:
        for isa in SIZES:
            parents = signs[isa], canonicals[isa], products[isa]
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                directory = build / target
                obj, archive = directory / MUL.MEMBER, directory / "libasm-crypto.a"
                member, contents = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + MUL.EXPORTED
                require(BINDER.archive_object(contents, MUL.MEMBER) == member, f"{target}: archive differs")
                index = BINDER.archive_binding(os_name, contents, member, export.encode(), MUL.MEMBER)
                probe = Path(scratch) / target
                LINKED.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, parents, nm, objdump)
                require(models.setdefault(isa, model) == model, f"{target}: different coefficient sign wrapper")
                code, sites, delta = model
                object_provenance(obj, os_name, isa, model, nm, objdump)
                evidence = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(contents),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_offsets": sites,
                    "callee_delta": delta,
                    "fp_sign": ancestors[target],
                }
                if os_name != "macos":
                    runner = directory / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(runner, os_name, isa, parents, nm, objdump) == model, f"{target}: runner differs")
                    evidence["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                report[target] = evidence
    return report, models, signs, canonicals, products


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    report, models, signs, canonicals, products = verify(build, nm, objdump, lld, lld_link, ld64)
    for binder, expected in ((sign, signs), (sign.canonical, canonicals), (MUL, products)):
        require((root / binder.IMAGE).read_text() == binder.image_source(expected), f"{binder.LEAF}: linked model differs")
    require((root / IMAGE).read_text() == image_source(models), "Fp2 sign-bit wrapper model differs")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, models, _, _, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        args.generate.write_text(image_source(models))
    else:
        report = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(report, indent=2, sort_keys=True))
