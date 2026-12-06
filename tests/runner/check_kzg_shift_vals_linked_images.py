#!/usr/bin/env python3
"""Bind the local KZG shift loop, its Montgomery one, and both linked FrMul sites."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_fr_from_u64_linked_images as u64
import check_kzg_fr_inverse_linked_images as pow_images
import check_kzg_fr_mul_linked_images as mul
from check_arm64_artifacts import archive_object, require
from check_kzg_roots_of_unity_linked_images import local_addresses
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgShiftValsImage.lean"
ENTRY = "crypto_kzg_shift_vals"
LAYOUT = {
    "arm64": ("arm64", 0x9c, (0x60, 0x70), 0x2c),
    "x86_64": ("x86", 0x84, (0x59, 0x6a), 0x17),
    "riscv64": ("riscv", 0x84, (0x54, 0x5e), 0x22),
}


def riscv_provenance(obj, original, code, start, record, relocs, nm):
    _, _, calls, literal = LAYOUT["riscv64"]
    raw_calls = [site + 4 * i for i, site in enumerate(calls)]
    branches = {0x46: "R_RISCV_BRANCH", 0x6c: "R_RISCV_RVC_JUMP"}
    symbols = local_addresses(obj, nm)
    expected = {(literal, "R_RISCV_PCREL_HI20"), (literal + 4, "R_RISCV_PCREL_LO12_I")}
    expected |= {(off, "R_RISCV_RELAX") for off in (literal, literal + 4, *raw_calls)}
    expected |= {(off, "R_RISCV_CALL_PLT") for off in raw_calls}
    expected |= set(branches.items())
    targets = {(off, kind): dest for off, kind, dest in relocs}
    require(len(relocs) == len(expected) and targets.keys() == expected, f"{obj}: unexpected relocations")
    require(all(dest == "*ABS*" for (_, kind), dest in targets.items() if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected relaxation marker")
    require(symbols[targets[(literal, "R_RISCV_PCREL_HI20")]] == record and
            symbols[targets[(literal + 4, "R_RISCV_PCREL_LO12_I")]] == start + literal,
            f"{obj}: unexpected literal relocation targets")
    load = bytes.fromhex("970e0000938e0e00")
    require(original[literal:literal + 8] == load, f"{obj}: unexpected literal placeholder")
    restored = bytearray(code)
    restored[literal:literal + 8] = load

    def relaxed(off):
        return off - 4 * sum(site < off for site in raw_calls)

    for off, kind in branches.items():
        site = relaxed(off)
        dest, width, mask = pow_images.rv_local_target(code, site, kind)
        require(dest == relaxed(symbols[targets[(off, kind)]] - start), f"{obj}: wrong local branch target")
        raw_branch = original[off:off + width]
        require(int.from_bytes(raw_branch, "little") == int.from_bytes(code[site:site + width], "little") & ~mask,
                f"{obj}: unexpected branch placeholder")
        restored[site:site + width] = raw_branch
    call = bytes.fromhex("97000000e7800000")
    for off, site in reversed(list(zip(raw_calls, calls))):
        require(original[off:off + 8] == call and targets[(off, "R_RISCV_CALL_PLT")] == mul.LEAF,
                f"{obj}: unexpected call relocation")
        restored[site:site + 4] = call
    require(restored == original, f"{obj}: RISC-V bytes differ outside checked relocations")


def provenance(obj, os_name, isa, code, nm, objdump):
    _, size, calls, literal = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    text = bytes(object_text(objdump, obj, section))
    record = text.find(mul.CONSTANT)
    require(record >= 0 and record == text.rfind(mul.CONSTANT), f"{obj}: ambiguous scalar record")
    require(text[record + 40:record + 72] == pow_images.ONE, f"{obj}: incorrect Montgomery one")
    raw_size = size + (8 if isa == "riscv64" else 0)
    entry = pow_images.find_local(obj, ENTRY, nm, raw_size if os_name == "linux" else None)
    original = text[entry:entry + raw_size]
    relocs = mul.relocs_at(obj, entry, raw_size, section, objdump)
    if isa == "riscv64":
        riscv_provenance(obj, original, code, entry, record, relocs, nm)
        return
    expected = []
    restored = bytearray(code)
    kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
            ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
            ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
    for site in calls:
        if kind:
            expected.append((site + int(isa == "x86_64"), kind, mul.LEAF))
            placeholder = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
            require(original[site:site + len(placeholder)] == placeholder, f"{obj}: incorrect call placeholder")
            restored[site:site + len(placeholder)] = placeholder
        else:
            require(pow_images.call_target(original, entry, site, isa) == pow_images.find_local(obj, mul.LEAF, nm),
                    f"{obj}: incorrect resolved call")
    if (os_name, isa) == ("macos", "x86_64"):
        expected.append((literal + 3, "X86_64_RELOC_SIGNED", "_" + pow_images.PUBLIC))
        restored[literal + 3:literal + 7] = original[literal + 3:literal + 7]
    else:
        require(pow_images.literal_pointer(original, entry, literal, isa, inverse=False) == record + 40,
                f"{obj}: incorrect resolved Montgomery-one address")
    require(sorted(expected) == sorted(relocs) and restored == original,
            f"{obj}: object differs outside checked relocations")


def linked(path, os_name, isa, nm, objdump, mul_model):
    _, size, calls, literal = LAYOUT[isa]
    entry = pow_images.find_local(path, ENTRY, nm, size if os_name == "linux" else None)
    target = pow_images.find_local(path, mul.LEAF, nm, mul.LAYOUT[isa][1] if os_name == "linux" else None)
    code = pow_images.code_at(path, os_name, isa, entry, size, ENTRY)
    for site in calls:
        require(pow_images.call_target(code, entry, site, isa) == target, f"{path}: FrMul call target differs")
    address = pow_images.literal_pointer(code, entry, literal, isa, inverse=False)
    require(address == target + mul_model[1] + 40 and u64.r2_bytes(path, os_name, isa, address) == pow_images.ONE,
            f"{path}: linked Montgomery-one region differs")
    return code, (mul.chunks(path, entry, code, isa, objdump), target - entry, address - entry)


def image_source(models):
    output = ["namespace Crypto.Kzg.ShiftVals"]
    for isa, (prefix, _, sites, _) in LAYOUT.items():
        instructions, target, literal = models[isa]
        output += ["", f"def {prefix}MultiplyDelta : Int := {target}", f"def {prefix}OneOffset : Nat := {literal}",
                   f"def {prefix}ValueCall : Nat := {sites[0]}", f"def {prefix}PowerCall : Nat := {sites[1]}",
                   f"def {prefix}Instructions : List (Array UInt8) := [",
                   ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in chunk) + "]" for chunk in instructions),
                   "]"]
    return "\n".join(output + ["", "end Crypto.Kzg.ShiftVals", ""])


def verify(build, root, nm, objdump, lld, lld_link, ld64):
    callee, mul_models = mul.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / mul.IMAGE).read_text() == mul.image_source(mul_models), "checked child image differs")
    receipts, models = {}, {}
    with TemporaryDirectory(prefix="kzg-shift-linked-") as tmp:
        for target in callee:
            os_name, isa = target.split("-", 1)
            folder = build / target
            archive, obj = folder / "libasm-crypto.a", folder / mul.MEMBER
            raw, object_raw = archive.read_bytes(), obj.read_bytes()
            require(archive_object(raw, mul.MEMBER) == object_raw, f"{target}: wrong archive member")
            exported = ("_" if os_name == "macos" else "") + pow_images.PUBLIC
            member = archive_binding(os_name, raw, object_raw, exported.encode(), mul.MEMBER)
            tool = {"linux": lld, "windows": lld_link, "macos": ld64}[os_name]
            executable = Path(tmp) / target
            subprocess.run(pow_images.link_command(tool, os_name, isa, exported, executable, archive), check=True)
            code, model = linked(executable, os_name, isa, nm, objdump, mul_models[isa])
            provenance(obj, os_name, isa, code, nm, objdump)
            require(models.setdefault(isa, model) == model, f"{target}: wrapper image differs across operating systems")
            evidence = {"archive_member_entry": member, "archive_sha256": pow_images.digest(raw),
                        "object_sha256": pow_images.digest(object_raw),
                        "relink_sha256": pow_images.digest(executable.read_bytes()),
                        "instruction_sha256": pow_images.digest(code),
                        "literal_sha256": pow_images.digest(pow_images.ONE), "callee": callee[target]}
            if os_name != "macos":
                runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                require(linked(runner, os_name, isa, nm, objdump, mul_models[isa])[1] == model,
                        f"{target}: shipped runner differs from the linked proof image")
                evidence["runner_sha256"] = pow_images.digest(runner.read_bytes())
            receipts[target] = evidence
    return receipts, models


def check(build, nm, root):
    receipts, models = verify(build, root, nm, "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    require((root / IMAGE).read_text() == image_source(models), "checked wrapper image differs")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    args = parser.parse_args()
    receipts, models = verify(args.build, args.root, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    actual = image_source(models)
    if args.derive_image:
        args.derive_image.write_text(actual)
    else:
        require((args.root / IMAGE).read_text() == actual, "checked wrapper image differs")
    print(json.dumps(receipts, indent=2, sort_keys=True))
