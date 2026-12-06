#!/usr/bin/env python3
"""Bind G2 doubling and its four checked Fp2 callees."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_bls_fp2_add_linked_images as add
import check_bls_fp2_square_linked_images as square
import check_bls_fp_add_linked_images as scalar_add
import check_bls_fp2_mul_linked_images as mul
import check_bls_fp2_sub_linked_images as sub
import check_bls_fp_sub_linked_images as artifact
from check_bls_fp12_cyclotomic_square_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink

LEAF = "crypto_bls_g2_double"
MODEL = "lean/Models/BlsG2DoubleImage.lean"
SIZES = {"arm64": 0x32C, "x86_64": 0x6AA, "riscv64": 0x1D2}
CALLEES = (add, sub, square, mul)
ORDER = (square, square, square, add, square, sub, sub, add, add, add, square,
         sub, sub, sub, mul, add, add, add, sub, add, mul)


def bind_callee(path, os_name, isa, callee, model, nm):
    instructions = model[isa][0]
    address, code = region(os_name, path, isa, callee.LEAF, callee.SIZES[isa], nm)
    require(code == b"".join(instructions), f"{path}: {callee.LEAF} differs")
    if isa == "riscv64":
        artifact.elf_executable_bytes(path, address + len(code), 2)
    return address


def inspect(path, os_name, isa, models, nm, objdump):
    base, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    instructions = artifact.chunks(path, base, raw, isa, objdump)
    targets = {callee: bind_callee(path, os_name, isa, callee, models[callee], nm) for callee in CALLEES}
    branches = calls(instructions, base, isa)
    require([target for _, target in branches] == [targets[callee] for callee in ORDER],
            f"{path}: unexpected ordered calls from G2 doubling")
    if isa == "riscv64":
        artifact.elf_executable_bytes(path, base + len(raw), 2)
    return instructions, tuple(site for site, _ in branches), tuple(targets[callee] - base for callee in CALLEES)


def check_object(obj, os_name, isa, model, nm, objdump):
    instructions, sites, _ = model
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    size = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    text = bytes(BINDER.object_text(objdump, obj, section))
    actual = text[entry:entry + size]
    expected = b"".join(instructions)
    recorded = artifact.relocs_at(obj, entry, size, section, objdump)
    required = []
    for i, (site, callee) in reversed(tuple(enumerate(zip(sites, ORDER)))):
        if isa == "riscv64":
            unrelaxed = site + 4 * i
            required.extend(((unrelaxed, "R_RISCV_CALL_PLT", callee.LEAF), (unrelaxed, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:site] + bytes.fromhex("97000000e7800000") + expected[site + 4:]
        elif isa == "arm64" and os_name == "windows":
            required.append((site, "IMAGE_REL_ARM64_BRANCH26", callee.LEAF))
            expected = expected[:site] + bytes.fromhex("00000094") + expected[site + 4:]
        elif isa == "x86_64" and os_name != "linux":
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            required.append((site + 1, kind, callee.LEAF))
            expected = expected[:site + 1] + bytes(4) + expected[site + 5:]
    require(sorted(recorded) == sorted(required), f"{obj}: unexpected G2 doubling relocations: {recorded!r}")
    require(actual == expected, f"{obj}: G2 doubling bytes differ outside checked relocations")


def image_source(models):
    lines = ["namespace Crypto.BlsG2Double"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        instructions, sites, deltas = models[isa]
        lines.append("")
        lines.append(f"def {name}Calls : List Nat := {list(sites)}")
        for callee, delta in zip(("Add", "Sub", "Square", "Mul"), deltas):
            lines.append(f"def {name}{callee}Delta : Int := {delta}")
        lines.append(f"def {name}Instructions : List (Array UInt8) := [")
        for i, chunk in enumerate(instructions):
            lines.append("  #[" + ", ".join(f"0x{byte:02x}" for byte in chunk) + "]" +
                         ("," if i + 1 < len(instructions) else ""))
        lines.append("]")
    return "\n".join(lines + ["", "end Crypto.BlsG2Double", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    children = {callee: callee.verify(build, nm, objdump, lld, lld_link, ld64) for callee in CALLEES}
    models = {callee: binding[1] for callee, binding in children.items()}
    for callee, model in models.items():
        require((root / callee.MODEL).read_text() == callee.image_source(model), f"{callee.LEAF} model differs")
    images, report = {}, {}
    with TemporaryDirectory() as tmp:
        for isa in SIZES:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "windows", "macos"):
                target = f"{os_name}-{isa}"
                folder = build / target
                obj, archive = folder / scalar_add.MEMBER, folder / "libasm-crypto.a"
                standalone, raw_archive = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + scalar_add.EXPORTED
                require(BINDER.archive_object(raw_archive, scalar_add.MEMBER) == standalone, f"{target}: archive member differs")
                selected = BINDER.archive_binding(os_name, raw_archive, standalone, export.encode(), scalar_add.MEMBER)
                probe = Path(tmp) / target
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, models, nm, objdump)
                require(images.setdefault(isa, model) == model, f"{target}: shared G2 doubling image differs")
                check_object(obj, os_name, isa, model, nm, objdump)
                if os_name != "macos":
                    runner = folder / ("runner" if os_name == "linux" else "runner.exe")
                    require(inspect(runner, os_name, isa, models, nm, objdump) == model,
                            f"{target}: runner G2 doubling image differs")
                report[target] = {
                    "archive_sha256": BINDER.sha256(raw_archive), "object_sha256": BINDER.sha256(standalone),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()), "code_sha256": BINDER.sha256(b"".join(model[0])),
                    "call_sites": model[1], "callee_deltas": model[2],
                    "callees": {callee.LEAF: binding[0][target] for callee, binding in children.items()},
                    "archive_member_offset": selected,
                }
    if generate:
        generate.write_text(image_source(images))
    else:
        require((root / MODEL).read_text() == image_source(images), "checked G2 doubling model differs")
        for callee in CALLEES:
            callee.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
