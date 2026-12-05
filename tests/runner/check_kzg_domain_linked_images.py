#!/usr/bin/env python3
"""Bind the domain setup wrapper and the roots and bit-reversal calls."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
import check_kzg_bit_reversal_linked_images as bit_reversal
import check_kzg_fr_inverse_linked_images as native
import check_kzg_roots_of_unity_linked_images as roots
from check_bls_fp_neg_linked_images import relocs_at
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgDomainImage.lean"
SYMBOL = "crypto_kzg_domain"
CALLEES = (roots.WRAPPER, bit_reversal.LEAF)
LAYOUT = {
    "arm64": ("arm64", 0x54, (0x24, 0x34)),
    "x86_64": ("x86", 0x3c, (0x16, 0x28)),
    "riscv64": ("riscv", 0x4e, (0x20, 0x2c)),
}


def provenance(obj, os_name, isa, code, nm, objdump):
    _, size, sites = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    original_size = size + (8 if isa == "riscv64" else 0)
    origin = native.find_local(obj, SYMBOL, nm, original_size if os_name == "linux" else None)
    text = bytes(object_text(objdump, obj, section))
    original = text[origin:origin + original_size]
    require(len(original) == original_size, f"{obj}: truncated domain instructions")
    relocations = relocs_at(obj, origin, original_size, section, objdump)
    reconstructed = bytearray(code)
    if isa == "riscv64":
        raw_sites = [site + 4 * index for index, site in enumerate(sites)]
        expected = [(raw, kind, target) for raw, callee in zip(raw_sites, CALLEES)
                    for kind, target in (("R_RISCV_CALL_PLT", callee), ("R_RISCV_RELAX", "*ABS*"))]
        placeholder = bytes.fromhex("97000000e7800000")
        for raw, linked in reversed(list(zip(raw_sites, sites))):
            require(original[raw:raw + 8] == placeholder, f"{obj}: wrong domain JAL relaxation placeholder")
            reconstructed[linked:linked + 4] = placeholder
    else:
        expected = []
        kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
        for site, callee in zip(sites, CALLEES):
            if kind:
                expected.append((site + int(isa == "x86_64"), kind, callee))
                placeholder = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
                require(original[site:site + len(placeholder)] == placeholder,
                        f"{obj}: wrong domain call relocation placeholder")
                reconstructed[site:site + len(placeholder)] = placeholder
            else:
                require(native.call_target(original, origin, site, isa) == native.find_local(obj, callee, nm),
                        f"{obj}: resolved domain call reaches wrong local symbol")
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected domain relocation")
    require(reconstructed == original, f"{obj}: domain image differs outside checked calls")


def linked(executable, os_name, isa, nm, objdump, roots_image, bit_image):
    _, size, sites = LAYOUT[isa]
    entry = native.find_local(executable, SYMBOL, nm, size if os_name == "linux" else None)
    code = native.code_at(executable, os_name, isa, entry, size, SYMBOL)
    displacements = []
    for site, callee, chunks in zip(sites, CALLEES, (roots_image, bit_image)):
        expected = b"".join(chunks)
        address = native.find_local(executable, callee, nm, len(expected) if os_name == "linux" else None)
        require(native.call_target(code, entry, site, isa) == address,
                f"{executable}: domain call does not reach checked {callee}")
        require(native.code_at(executable, os_name, isa, address, len(expected), callee) == expected,
                f"{executable}: domain callee {callee} has different instructions")
        displacements.append(address - entry)
    return code, (roots.fr.chunks(executable, entry, code, isa, objdump), *displacements)


def image_source(models):
    output = ["namespace Crypto.Kzg.Domain"]
    for isa, (prefix, _, calls) in LAYOUT.items():
        instructions, roots_delta, reversal_delta = models[isa]
        output += ["", f"def {prefix}RootsDelta : Int := {roots_delta}",
                   f"def {prefix}ReversalDelta : Int := {reversal_delta}",
                   f"def {prefix}RootsCall : Nat := {calls[0]}",
                   f"def {prefix}ReversalCall : Nat := {calls[1]}",
                   f"def {prefix}Instructions : List (Array UInt8) := [",
                   ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in op) + "]" for op in instructions),
                   "]"]
    return "\n".join(output + ["", "end Crypto.Kzg.Domain", ""])


def verify(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    root_receipts, root_images = roots.verify(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    bit_receipts, bit_images = bit_reversal.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / roots.IMAGE).read_text() == roots.image_source(root_images), "roots wrapper image differs")
    require((root / bit_reversal.SOURCE).read_text() == bit_reversal.image_source(bit_images), "bit reversal image differs")
    results, models = {}, {}
    with TemporaryDirectory(prefix="kzg-domain-linked-") as directory:
        for target in root_receipts:
            os_name, isa = target.split("-", 1)
            tool = {"linux": lld, "windows": lld_link, "macos": ld64}[os_name]
            folder = build / target
            archive = folder / "libasm-crypto.a"
            obj = folder / native.MEMBER
            source, member = archive.read_bytes(), obj.read_bytes()
            require(archive_object(source, native.MEMBER) == member, f"{target}: archive member differs")
            public = "_" + native.PUBLIC if os_name == "macos" else native.PUBLIC
            indexed = archive_binding(os_name, source, member, public.encode(), native.MEMBER)
            executable = Path(directory) / target
            subprocess.run(native.link_command(tool, os_name, isa, public, executable, archive), check=True)
            code, model = linked(executable, os_name, isa, nm, objdump, root_images[isa][0], bit_images[isa])
            require(models.setdefault(isa, model) == model, f"{target}: domain executable differs within ISA")
            provenance(obj, os_name, isa, code, nm, objdump)
            evidence = {"archive_member_entry": indexed, "archive_sha256": native.digest(source),
                        "object_sha256": native.digest(member), "instruction_sha256": native.digest(code),
                        "relink_sha256": native.digest(executable.read_bytes()),
                        "callee_roots": root_receipts[target], "callee_bit_reversal": bit_receipts[target]}
            if os_name != "macos":
                runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                require(linked(runner, os_name, isa, nm, objdump, root_images[isa][0], bit_images[isa])[1] == model,
                        f"{target}: linked runner domain differs")
                evidence["runner_sha256"] = native.digest(runner.read_bytes())
            results[target] = evidence
    return results, models


def check(build, nm, root):
    receipts, models = verify(build, nm, root)
    require((root / IMAGE).read_text() == image_source(models), "domain executable image differs")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image:
        receipts, models = verify(options.build, "llvm-nm", ROOT)
        options.derive_image.write_text(image_source(models))
    else:
        receipts = check(options.build, "llvm-nm", ROOT)
    print(json.dumps(receipts, indent=2, sort_keys=True))
