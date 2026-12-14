#!/usr/bin/env python3
"""Bind the native Fr inverse tail transfer and r−2 literal to qualified FrPow."""
import argparse
import json
import re
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_fr_mul_linked_images as fr
import check_kzg_fr_pow_linked_images as pow_check
from check_kzg_fr_inverse_linked_images import (
    EXPONENT, INVERSE, POWER, PUBLIC, code_at, digest, find_local, link_command, rv_local_target,
)
from check_kzg_fr_from_digest_linked_images import r2_bytes
from check_arm64_artifacts import require
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgFrInverseQualifiedImage.lean"
LAYOUT = {"arm64": ("arm64", 12, 4, 8), "x86_64": ("x86", 15, 3, 10),
          "riscv64": ("riscv", 12, 2, 10)}


def locations(code, entry, isa):
    _, _, literal, jump = LAYOUT[isa]
    if isa == "x86_64":
        require(code[:6] == bytes.fromhex("4889f2488d35") and code[jump] == 0xe9,
                "unexpected x86 inverse prefix")
        displacement = lambda start: int.from_bytes(code[start:start + 4], "little", signed=True)
        return entry + jump + displacement(literal + 3), entry + jump + 5 + displacement(jump + 1)
    if isa == "arm64":
        move, adr, branch = struct.unpack("<III", code)
        require(move == 0xaa0103e2 and adr & 0x9f00001f == 0x10000001 and branch >> 26 == 5,
                "unexpected ARM inverse prefix")
        offset = fr.signed(((adr >> 5 & 0x7ffff) << 2) | (adr >> 29 & 3), 21)
        return entry + literal + offset, entry + jump + 4 * fr.signed(branch & 0x3ffffff, 26)
    move, hi, lo, _ = struct.unpack("<HIIH", code)
    require(move == 0x862e and hi & 0xfff == 0x597 and lo & 0xfffff == 0x58593,
            "unexpected RISC-V inverse prefix")
    target, _, _ = rv_local_target(code, jump, "R_RISCV_RVC_JUMP")
    return entry + literal + fr.signed(hi >> 12, 20) * 4096 + fr.signed(lo >> 20, 12), entry + target


# In caller-name order. Each byte string sets the input and result registers just
# before the call. The interpolation shift and work area are distinct caller
# regions; the other four call sites use distinct 32-byte frame slots.
CALLERS = ("fft", "coset_fft", "evaluate", "interpolate", "batch_inverse")
CALL_ARGUMENTS = {
    "arm64": ("e0030091e1830091", "e0030091e1830091", "e0030091e1030191",
              "80020091c1022091", "e0030091e1830091"),
    "x86_64": ("488d3c24488d742438", "488d3c24488d742420", "488d3c24488d742440",
               "488d7d00498db500080000", "488d3c24488d742420"),
    "riscv64": ("0a850c10", "0a850c10", "0a858c00", "4a85854fae0fb305fa01", "0a850c10"),
}
CALL_RELOCATIONS = {
    ("linux", "riscv64"): "R_RISCV_CALL_PLT",
    ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
    ("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
    ("macos", "x86_64"): "X86_64_RELOC_BRANCH",
}


def caller_provenance(obj, os_name, isa, text, nm, objdump):
    disassembly = subprocess.check_output([objdump, "-dr", obj], text=True)
    relocation = CALL_RELOCATIONS.get((os_name, isa))
    if relocation:
        matches = re.findall(rf"^\s*([0-9a-f]+):\s+{relocation}\s+{INVERSE}$", disassembly, re.M)
        calls = [int(match, 16) - (isa == "x86_64") for match in matches]
    else:
        matches = re.findall(rf"^\s*([0-9a-f]+):[^\n]*\s(?:bl|callq?)\s+[^\n]+ <{INVERSE}>$",
                             disassembly, re.M)
        calls = [int(match, 16) for match in matches]
    require(len(calls) == len(CALLERS), f"{obj}: expected five direct inverse callers")
    symbols = []
    for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines():
        fields = line.split()
        if len(fields) == 3 and fields[1].lower() == "t" and fields[2].lstrip("_").startswith("crypto_"):
            symbols.append((int(fields[0], 16), fields[2].lstrip("_")))
    receipts = {}
    expected = {"crypto_kzg_" + name: setup for name, setup in zip(CALLERS, CALL_ARGUMENTS[isa], strict=True)}
    for address in calls:
        entry, name = max((entry, name) for entry, name in symbols if entry <= address)
        require(name in expected and name not in receipts, f"{obj}: unexpected inverse caller {name}")
        setup = expected[name]
        arguments = bytes.fromhex(setup)
        require(text[address - len(arguments):address] == arguments,
                f"{obj}: {name} inverse arguments differ")
        if isa == "x86_64":
            require(text[address] == 0xe8, f"{obj}: {name} lacks a direct call")
        receipts[name] = {"call_offset": address - entry, "argument_bytes": setup}
    require(receipts.keys() == expected.keys(), f"{obj}: inverse caller set differs")
    return receipts


def object_provenance(obj, os_name, isa, linked, nm, objdump):
    _, size, literal, jump = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    text = bytes(object_text(objdump, obj, section))
    origin = find_local(obj, INVERSE, nm, size if os_name == "linux" else None)
    record = text.find(fr.CONSTANT)
    require(record >= 0 and record == text.rfind(fr.CONSTANT), f"{obj}: ambiguous Fr modulus record")
    exponent = record + 104
    require(text[exponent:exponent + 32] == EXPONENT, f"{obj}: incorrect object exponent")
    raw = text[origin:origin + size]
    relocations = fr.relocs_at(obj, origin, size, section, objdump)
    normalized = bytearray(linked)
    if isa == "riscv64":
        symbols = {}
        for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines():
            columns = line.split()
            if len(columns) == 3:
                symbols[columns[-1]] = int(columns[0], 16)
        sites = {(off, kind): symbol for off, kind, symbol in relocations}
        require(len(sites) == len(relocations) == 5 and sites.get((jump, "R_RISCV_RVC_JUMP")) == POWER
                and sites.get((literal, "R_RISCV_RELAX")) == "*ABS*"
                and sites.get((literal + 4, "R_RISCV_RELAX")) == "*ABS*"
                and symbols.get(sites.get((literal, "R_RISCV_PCREL_HI20"))) == exponent
                and symbols.get(sites.get((literal + 4, "R_RISCV_PCREL_LO12_I"))) == origin + literal,
                f"{obj}: wrong RISC-V inverse relocations")
        normalized[literal:] = bytes.fromhex("970500009385050001a0")
    else:
        expected = []
        if os_name == "macos" and isa == "x86_64":
            public = "_" + PUBLIC
            expected.append((literal + 3, "X86_64_RELOC_SIGNED", public))
            public_address = int(next(line.split()[0] for line in
                subprocess.check_output([nm, "-an", obj], text=True).splitlines() if line.split()[-1:] == [public]), 16)
            normalized[literal + 3:jump] = (exponent - public_address).to_bytes(4, "little", signed=True)
        else:
            require(locations(raw, origin, isa)[0] == exponent, f"{obj}: wrong resolved exponent address")
        branch = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                  ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                  ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
        if branch:
            expected.append((jump + (isa == "x86_64"), branch, POWER))
            normalized[jump:] = bytes.fromhex("00000014" if isa == "arm64" else "e900000000")
        else:
            require(locations(raw, origin, isa)[1] == find_local(obj, POWER, nm),
                    f"{obj}: wrong resolved exponentiation entry")
        require(sorted(relocations) == sorted(expected), f"{obj}: unexpected inverse relocations")
    require(raw == normalized, f"{obj}: inverse bytes differ outside their exact relocation sites")
    return caller_provenance(obj, os_name, isa, text, nm, objdump)


def verify(build, nm="llvm-nm", objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link",
           ld64="ld64.lld", *, root=ROOT):
    child_receipts, child_models, multiply_models = pow_check.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / pow_check.IMAGE).read_text() == pow_check.image_source(child_models), "qualified Pow image changed")
    require((root / fr.IMAGE).read_text() == fr.image_source(multiply_models), "qualified Mul image changed")
    receipts, models = {}, {}
    with TemporaryDirectory(prefix="fr-inverse-linked-") as directory:
        for target, child_receipt in child_receipts.items():
            os_name, isa = target.removesuffix("-sha").split("-", 1)
            variant = "-sha" if target.endswith("-sha") else ""
            folder = build / f"{os_name}-{isa}"
            member = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
            obj, archive = folder / member, folder / f"libasm-crypto{variant}.a"
            public = "_" + PUBLIC if os_name == "macos" else PUBLIC
            archive_entry = archive_binding(os_name, archive.read_bytes(), obj.read_bytes(), public.encode(), member)
            probe = Path(directory) / target
            tool = {"linux": lld, "windows": lld_link, "macos": ld64}[os_name]
            subprocess.run(link_command(tool, os_name, isa, public, probe, archive), check=True)

            def inspect(path):
                _, n, _, _ = LAYOUT[isa]
                entry = find_local(path, INVERSE, nm, n if os_name == "linux" else None)
                code = code_at(path, os_name, isa, entry, n, INVERSE)
                exp, child = locations(code, entry, isa)
                pow_entry, _, mul_delta, _ = pow_check.linked(path, os_name, isa, nm, multiply_models[isa])
                require(child == pow_entry, f"{path}: tail transfer does not enter qualified Pow")
                record = child + mul_delta + multiply_models[isa][1]
                require(exp == record + 104 and r2_bytes(path, os_name, isa, exp) == EXPONENT,
                        f"{path}: incorrect linked r−2 exponent")
                suffix = fr.elf_executable_bytes(path, entry + n, 2) if isa == "riscv64" else b""
                return entry, code, child - entry, exp - entry, suffix

            entry, code, power_delta, exponent_delta, suffix = inspect(probe)
            callers = object_provenance(obj, os_name, isa, code, nm, objdump)
            model = (fr.chunks(probe, entry, code, isa, objdump), power_delta, exponent_delta, suffix)
            require(models.setdefault(isa, model) == model, f"{target}: inverse image differs within ISA")
            receipt = {
                "archive_member_entry": archive_entry, "object_sha256": digest(obj.read_bytes()),
                "archive_sha256": digest(archive.read_bytes()), "relink_sha256": digest(probe.read_bytes()),
                "instruction_sha256": digest(code), "exponent_sha256": digest(EXPONENT),
                "power_delta": power_delta, "exponent_delta": exponent_delta, "power_receipt": child_receipt,
                "direct_callers": callers,
            }
            if suffix:
                receipt["fetch_suffix"] = suffix.hex()
            if os_name != "macos":
                runner = folder / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
                require(inspect(runner)[1:] == (code, power_delta, exponent_delta, suffix),
                        f"{target}: runner inverse differs from archive relink")
                receipt["runner_sha256"] = digest(runner.read_bytes())
            receipts[target] = receipt
    return receipts, models


def image_source(models):
    source = ["namespace Crypto.Kzg.FrInverse.Qualified"]
    for isa, (prefix, _, _, _) in LAYOUT.items():
        instructions, power_delta, exponent_delta, suffix = models[isa]
        array = lambda data: "#[" + ", ".join(f"0x{b:02x}" for b in data) + "]"
        source += ["", f"def {prefix}PowerDelta : Int := {power_delta}",
                   f"def {prefix}ExponentDelta : Nat := {exponent_delta}",
                   f"def {prefix}Suffix : Array UInt8 := {array(suffix)}",
                   f"def {prefix}Prefix : List (Array UInt8) := [",
                   ",\n".join(f"  {array(op)}" for op in instructions), "]"]
    return "\n".join(source + ["", "end Crypto.Kzg.FrInverse.Qualified", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    receipts, models = verify(build, nm, objdump, lld, lld_link, ld64, root=root)
    require((root / IMAGE).read_text() == image_source(models), "qualified inverse image differs")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image:
        receipts, models = verify(options.build)
        options.derive_image.write_text(image_source(models))
    else:
        receipts = check(options.build, "llvm-nm", ROOT)
    print(json.dumps(receipts, sort_keys=True, indent=2))
