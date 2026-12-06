#!/usr/bin/env python3
"""Bind the local blob parser and the exact child parser it calls."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_fr_from_bytes_linked_images as parser
import check_kzg_fr_inverse_linked_images as pow_images
import check_kzg_fr_mul_linked_images as mul
from check_arm64_artifacts import archive_object, require
from check_kzg_roots_of_unity_linked_images import local_addresses
from check_kzg_bit_reversal_linked_images import RELOC_FIELDS, encode_displacement
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgBlobToPolyImage.lean"
ENTRY = "crypto_kzg_blob_to_poly"
LAYOUT = {
    "arm64": ("arm64", 0x6c, 0x3c),
    "x86_64": ("x86", 0x51, 0x2d),
    "riscv64": ("riscv", 0x5c, 0x32),
}


def rv_provenance(obj, owner, original, code, call, relocs, nm):
    branches = {0x24: "R_RISCV_BRANCH", 0x3a: "R_RISCV_RVC_BRANCH", 0x3e: "R_RISCV_RVC_JUMP"}
    expected = set(branches.items()) | {(call, "R_RISCV_CALL_PLT"), (call, "R_RISCV_RELAX")}
    records = {(off, kind): target for off, kind, target in relocs}
    require(len(relocs) == len(expected) and records.keys() == expected, f"{obj}: unexpected RV relocations")
    require(records[(call, "R_RISCV_CALL_PLT")] == parser.WRAPPER and records[(call, "R_RISCV_RELAX")] == "*ABS*",
            f"{obj}: wrong parser call relocation")
    symbols = local_addresses(obj, nm)

    def relaxed(off):
        return off - 4 * (off > call)

    restored = bytearray(code)
    for raw_site, kind in branches.items():
        target = records[(raw_site, kind)]
        require(target in symbols, f"{obj}: unresolved local relocation")
        site = relaxed(raw_site)
        width, _, _ = RELOC_FIELDS[kind]
        placeholder = original[raw_site:raw_site + width]
        delta = relaxed(symbols[target] - owner) - site
        require(encode_displacement(placeholder, delta, kind) == code[site:site + width],
                f"{obj}: wrong local control transfer or non-branch bytes differ")
        restored[site:site + width] = placeholder
    call_stub = bytes.fromhex("97000000e7800000")
    require(original[call:call + 8] == call_stub, f"{obj}: unexpected raw parser call")
    restored[call:call + 4] = call_stub
    require(restored == original, f"{obj}: unexpected linked change beyond relocations")


def object_provenance(obj, os_name, isa, code, nm, objdump):
    _, size, call = LAYOUT[isa]
    raw_size = size + (4 if isa == "riscv64" else 0)
    section = "__text" if os_name == "macos" else ".text"
    text = bytes(object_text(objdump, obj, section))
    start = pow_images.find_local(obj, ENTRY, nm, raw_size if os_name == "linux" else None)
    original = text[start:start + raw_size]
    relocs = mul.relocs_at(obj, start, raw_size, section, objdump)
    if isa == "riscv64":
        rv_provenance(obj, start, original, code, call, relocs, nm)
        return
    kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
            ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
            ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
    if kind is None:
        dest = pow_images.find_local(obj, parser.WRAPPER, nm)
        require(not relocs and original == code and pow_images.call_target(original, start, call, isa) == dest,
                f"{obj}: resolved parser call or instruction bytes differ")
        return
    offset = call + int(isa == "x86_64")
    require(relocs == [(offset, kind, parser.WRAPPER)], f"{obj}: wrong direct parser relocation")
    placeholder = bytes.fromhex("e800000000" if isa == "x86_64" else "00000094")
    require(original == code[:call] + placeholder + code[call + len(placeholder):],
            f"{obj}: non-call bytes or raw parser placeholder differ")


def linked(path, os_name, isa, nm, objdump, parser_model, mul_model):
    _, size, call = LAYOUT[isa]
    start = pow_images.find_local(path, ENTRY, nm, size if os_name == "linux" else None)
    code = pow_images.code_at(path, os_name, isa, start, size, ENTRY)
    parser_pc, parser_code, mul_delta = parser.check_linked(path, os_name, isa, nm)
    parser_ops, expected_delta, radix = parser_model
    require(pow_images.call_target(code, start, call, isa) == parser_pc,
            f"{path}: call must enter the exact canonical field parser")
    require(parser_code == b"".join(parser_ops) and mul_delta == expected_delta,
            f"{path}: parser image or Montgomery call displacement differs")
    require(parser.r2_target(parser_code, parser_pc, isa) == parser_pc + radix and
            parser.r2_bytes(path, os_name, isa, parser_pc + radix) == parser.R2,
            f"{path}: parser R² binding differs")
    parser.check_callee(path, os_name, isa, parser_pc + mul_delta, mul_model)
    return code, (mul.chunks(path, start, code, isa, objdump), parser_pc - start)


def image_source(models):
    lines = ["namespace Crypto.Kzg.BlobToPoly"]
    for isa, (name, _, call) in LAYOUT.items():
        chunks, delta = models[isa]
        lines += ["", f"def {name}ParserDelta : Int := {delta}", f"def {name}ParserCall : Nat := {call}",
                  f"def {name}Instructions : List (Array UInt8) := ["]
        lines += ["  #[" + ", ".join(f"0x{x:02x}" for x in raw) + "]," for raw in chunks]
        lines.append("]")
    return "\n".join(lines + ["", "end Crypto.Kzg.BlobToPoly", ""])


def verify(build, root, nm, objdump, lld, lld_link, ld64):
    child, parser_models, mul_models = parser.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / parser.IMAGE).read_text() == parser.image_source(parser_models), "checked Fr parser model differs")
    models, receipts = {}, {}
    with TemporaryDirectory(prefix="blob-to-poly-links-") as directory:
        for platform in child:
            os_name, isa = platform.split("-", 1)
            folder = build / platform
            archive, obj = folder / "libasm-crypto.a", folder / parser.MEMBER
            source, object_bytes = archive.read_bytes(), obj.read_bytes()
            require(archive_object(source, parser.MEMBER) == object_bytes, f"{platform}: wrong archive member")
            public = ("_" if os_name == "macos" else "") + parser.PUBLIC
            entry = archive_binding(os_name, source, object_bytes, public.encode(), parser.MEMBER)
            tool = {"linux": lld, "windows": lld_link, "macos": ld64}[os_name]
            probe = Path(directory) / platform
            subprocess.run(pow_images.link_command(tool, os_name, isa, public, probe, archive), check=True)
            code, model = linked(probe, os_name, isa, nm, objdump, parser_models[isa], mul_models[isa])
            object_provenance(obj, os_name, isa, code, nm, objdump)
            require(models.setdefault(isa, model) == model, f"{platform}: wrapper differs within ISA")
            receipt = {"archive_member_entry": entry, "archive_sha256": parser.digest(source),
                       "object_sha256": parser.digest(object_bytes), "relink_sha256": parser.digest(probe.read_bytes()),
                       "instruction_sha256": parser.digest(code), "callee_receipt": child[platform]}
            if os_name != "macos":
                runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                require(linked(runner, os_name, isa, nm, objdump, parser_models[isa], mul_models[isa])[1] == model,
                        f"{platform}: shipped runner differs from checked image")
                receipt["runner_sha256"] = parser.digest(runner.read_bytes())
            receipts[platform] = receipt
    return receipts, models


def check(build, nm, root):
    receipts, models = verify(build, root, nm, "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    require((root / IMAGE).read_text() == image_source(models), "checked blob parser image differs")
    return receipts


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--root", type=Path, default=ROOT)
    args.add_argument("--build", type=Path, default=ROOT / "build")
    args.add_argument("--derive-image", type=Path)
    options = args.parse_args()
    if options.derive_image:
        receipts, models = verify(options.build, options.root, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        options.derive_image.write_text(image_source(models))
    else:
        receipts = check(options.build, "llvm-nm", options.root)
    print(json.dumps(receipts, indent=2, sort_keys=True))
