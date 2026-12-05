#!/usr/bin/env python3
"""Bind the roots-of-unity wrapper and all three linked callees."""

import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
import check_kzg_fr_inverse_linked_images as power
import check_kzg_fr_from_u64_linked_images as u64
import check_kzg_fr_mul_linked_images as fr
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgRootsOfUnityImage.lean"
WRAPPER = "crypto_kzg_roots_of_unity"
CALLEES = (u64.WRAPPER, power.POWER, power.MULTIPLY)
EXPONENT = (fr.P - 1).to_bytes(32, "little")
LAYOUT = {
    "arm64": ("arm64", 0xf0, (0x7c, 0x8c, 0xc4), (0x38, 0x90)),
    "x86_64": ("x86", 0xd8, (0x60, 0x73, 0xbe), ((0x18, 0x1f, 0x26, 0x2d), 0x78)),
    "riscv64": ("riscv", 0xec, (0x84, 0x8e, 0xc6), (0x38, 0x92)),
}


def pools(code, pc, isa):
    _, _, _, (exponent, one) = LAYOUT[isa]
    one_ptr = power.literal_pointer(code, pc, one, isa, inverse=False)
    if isa == "x86_64":
        offsets = []
        for site, modrm in zip(exponent, (0x05, 0x0d, 0x15, 0x1d)):
            require(code[site:site + 3] == bytes((0x4c, 0x8b, modrm)), "incorrect exponent load")
            offsets.append(pc + site + 7 + int.from_bytes(code[site + 3:site + 7], "little", signed=True))
        require(offsets == [offsets[0] + 8 * i for i in range(4)], "noncontiguous exponent limbs")
        return offsets[0], one_ptr
    if isa == "arm64":
        word, = struct.unpack_from("<I", code, exponent)
        require(word & 0x9f00001f == 0x1000000b, "expected ADR x11, exponent")
        displacement = ((word >> 5 & 0x7ffff) << 2) | (word >> 29 & 3)
        return pc + exponent + fr.signed(displacement, 21), one_ptr
    upper, lower = struct.unpack_from("<II", code, exponent)
    require(upper & 0xfff == 0x397 and lower & 0xfffff == 0x38393,
            "expected AUIPC/ADDI into t2")
    return pc + exponent + fr.signed(upper >> 12, 20) * 4096 + fr.signed(lower >> 20, 12), one_ptr


def local_addresses(obj, nm):
    result = {}
    for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines():
        columns = line.split()
        if len(columns) == 3 and re.fullmatch(r"[0-9a-fA-F]+", columns[0]):
            result[columns[2]] = int(columns[0], 16)
    return result


def riscv_provenance(obj, source, code, origin, record, nm, relocations):
    _, _, call_sites, (exponent, one) = LAYOUT["riscv64"]
    raw_calls = [site + 4 * i for i, site in enumerate(call_sites)]
    raw_pools = [(exponent, exponent, record + 136, bytes.fromhex("9703000093830300")),
                 (one + 8, one, record, bytes.fromhex("970e0000938e0e00"))]
    local = {0x28: "R_RISCV_BRANCH", 0x2e: "R_RISCV_RVC_JUMP",
             0xbe: "R_RISCV_BRANCH", 0xd8: "R_RISCV_RVC_JUMP"}
    wanted = list(local.items())
    for site in raw_calls:
        wanted.extend(((site, "R_RISCV_CALL_PLT"), (site, "R_RISCV_RELAX")))
    for site, _, _, _ in raw_pools:
        wanted.extend(((site, "R_RISCV_PCREL_HI20"), (site, "R_RISCV_RELAX"),
                       (site + 4, "R_RISCV_PCREL_LO12_I"), (site + 4, "R_RISCV_RELAX")))
    require(sorted((off, kind) for off, kind, _ in relocations) == sorted(wanted),
            f"{obj}: unexpected roots RISC-V relocations")
    require(all(target == "*ABS*" for _, kind, target in relocations if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected relaxation relocation target")
    targets = {(off, kind): target for off, kind, target in relocations}
    symbols = local_addresses(obj, nm)
    candidate = bytearray(code)

    def relaxed(offset):
        return offset - 4 * sum(call < offset for call in raw_calls)

    for raw, linked, expected_address, placeholder in raw_pools:
        require(symbols[targets[(raw, "R_RISCV_PCREL_HI20")]] == expected_address and
                symbols[targets[(raw + 4, "R_RISCV_PCREL_LO12_I")]] == origin + raw,
                f"{obj}: incorrect pool relocation target")
        require(source[raw:raw + 8] == placeholder, f"{obj}: incorrect pool relocation placeholder")
        candidate[linked:linked + 8] = placeholder
    for source_pc, kind in local.items():
        offset = relaxed(source_pc)
        target, width, mask = power.rv_local_target(code, offset, kind)
        require(target == relaxed(symbols[targets[(source_pc, kind)]] - origin),
                f"{obj}: relocated branch reaches the wrong label")
        original = source[source_pc:source_pc + width]
        require(int.from_bytes(original, "little") == int.from_bytes(code[offset:offset + width], "little") & ~mask,
                f"{obj}: invalid branch relocation placeholder")
        candidate[offset:offset + width] = original
    placeholder = bytes.fromhex("97000000e7800000")
    for raw, linked, callee in reversed(list(zip(raw_calls, call_sites, CALLEES))):
        require(targets[(raw, "R_RISCV_CALL_PLT")] == callee and source[raw:raw + 8] == placeholder,
                f"{obj}: incorrect callable relocation or placeholder")
        candidate[linked:linked + 4] = placeholder
    require(candidate == source, f"{obj}: roots instructions differ outside checked relocations")


def provenance(obj, os_name, isa, code, nm, objdump):
    _, size, calls, (exp, one) = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    text = bytes(object_text(objdump, obj, section))
    record = text.find(fr.CONSTANT)
    require(record >= 0 and record == text.rfind(fr.CONSTANT), f"{obj}: ambiguous Fr scalar record")
    require(text[record + 40:record + 72] == power.ONE and text[record + 136:record + 168] == EXPONENT,
            f"{obj}: incorrect exponent or Montgomery one bytes")
    original_size = size + (12 if isa == "riscv64" else 0)
    origin = power.find_local(obj, WRAPPER, nm, original_size if os_name == "linux" else None)
    original = text[origin:origin + original_size]
    require(len(original) == original_size, f"{obj}: truncated roots instructions")
    relocations = fr.relocs_at(obj, origin, original_size, section, objdump)
    if isa == "riscv64":
        riscv_provenance(obj, original, code, origin, record, nm, relocations)
        return
    wanted = []
    candidate = bytearray(code)
    kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
            ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
            ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
    for site, callee in zip(calls, CALLEES):
        if kind:
            offset = site + int(isa == "x86_64")
            wanted.append((offset, kind, callee))
            placeholder = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
            require(original[site:site + len(placeholder)] == placeholder, f"{obj}: invalid call placeholder")
            candidate[site:site + len(placeholder)] = placeholder
        else:
            require(power.call_target(original, origin, site, isa) == power.find_local(obj, callee, nm),
                    f"{obj}: resolved call reaches wrong callee")
    if os_name == "macos" and isa == "x86_64":
        for site in (*exp, one):
            wanted.append((site + 3, "X86_64_RELOC_SIGNED", "_" + power.PUBLIC))
            candidate[site + 3:site + 7] = original[site + 3:site + 7]
    else:
        require(pools(original, origin, isa) == (record + 136, record + 40), f"{obj}: incorrect resolved pools")
    require(sorted(wanted) == sorted(relocations), f"{obj}: unexpected object relocations")
    require(candidate == original, f"{obj}: roots instructions differ outside checked relocations")


def linked(path, os_name, isa, nm, objdump, mul_model):
    _, size, calls, _ = LAYOUT[isa]
    entry = power.find_local(path, WRAPPER, nm, size if os_name == "linux" else None)
    code = power.code_at(path, os_name, isa, entry, size, WRAPPER)
    u64_entry, _, delta = u64.check_linked(path, os_name, isa, nm)
    power_link = power.linked(path, os_name, isa, nm, mul_model)
    targets = (u64_entry, power_link[2], power_link[4])
    require(u64_entry + delta == targets[2], "u64 conversion and FrPow use different FrMul entry points")
    for site, target, name in zip(calls, targets, CALLEES):
        require(power.call_target(code, entry, site, isa) == target, f"{path}: incorrect {name} call")
    e, one = pools(code, entry, isa)
    record = targets[2] + mul_model[1]
    require((e, one) == (record + 136, record + 40), f"{path}: incorrect scalar record offsets")
    require(u64.r2_bytes(path, os_name, isa, e) == EXPONENT and
            u64.r2_bytes(path, os_name, isa, one) == power.ONE, f"{path}: incorrect scalar literals")
    chunks = fr.chunks(path, entry, code, isa, objdump)
    return code, (chunks, *(address - entry for address in (*targets, e, one)))


def image_source(models):
    output = ["namespace Crypto.Kzg.RootsOfUnity"]
    for isa, (prefix, _, sites, _) in LAYOUT.items():
        code, conversion, exponentiation, multiplication, exponent, one = models[isa]
        output += ["", f"def {prefix}FromU64Delta : Int := {conversion}",
                   f"def {prefix}PowerDelta : Int := {exponentiation}",
                   f"def {prefix}MultiplyDelta : Int := {multiplication}",
                   f"def {prefix}ExponentOffset : Nat := {exponent}", f"def {prefix}OneOffset : Nat := {one}",
                   f"def {prefix}FromU64Call : Nat := {sites[0]}", f"def {prefix}PowerCall : Nat := {sites[1]}",
                   f"def {prefix}MultiplyCall : Nat := {sites[2]}",
                   f"def {prefix}Instructions : List (Array UInt8) := [",
                   ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in chunk) + "]" for chunk in code),
                   "]"]
    return "\n".join(output + ["", "end Crypto.Kzg.RootsOfUnity", ""])


def verify(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    power_receipts, power_models, mul_models = power.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / power.IMAGE).read_text() == power.image_source(power_models), "FrPow image differs")
    require((root / fr.IMAGE).read_text() == fr.image_source(mul_models), "FrMul image differs")
    u64_receipts, u64_models, _ = u64.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / u64.IMAGE).read_text() == u64.image_source(u64_models), "FrFromU64 image differs")
    result, models = {}, {}
    with TemporaryDirectory(prefix="kzg-roots-linked-") as tmp:
        for target in power_receipts:
            os_name, isa = target.split("-", 1)
            tool = {"linux": lld, "windows": lld_link, "macos": ld64}[os_name]
            folder = build / target
            archive = folder / "libasm-crypto.a"
            obj = folder / power.MEMBER
            raw = archive.read_bytes()
            object_raw = obj.read_bytes()
            require(archive_object(raw, power.MEMBER) == object_raw, f"{target}: archive member differs")
            public = "_" + power.PUBLIC if os_name == "macos" else power.PUBLIC
            member = archive_binding(os_name, raw, object_raw, public.encode(), power.MEMBER)
            executable = Path(tmp) / target
            subprocess.run(power.link_command(tool, os_name, isa, public, executable, archive), check=True)
            code, image = linked(executable, os_name, isa, nm, objdump, mul_models[isa])
            require(models.setdefault(isa, image) == image, f"{target}: roots image differs within its ISA")
            provenance(obj, os_name, isa, code, nm, objdump)
            receipt = {"archive_member_entry": member, "archive_sha256": power.digest(raw),
                       "object_sha256": power.digest(object_raw), "relink_sha256": power.digest(executable.read_bytes()),
                       "instruction_sha256": power.digest(code), "montgomery_one_sha256": power.digest(power.ONE),
                       "modulus_minus_one_sha256": power.digest(EXPONENT), "callees_power": power_receipts[target],
                       "callee_from_u64": u64_receipts[target]}
            if os_name != "macos":
                runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                require(linked(runner, os_name, isa, nm, objdump, mul_models[isa])[1] == image,
                        f"{target}: runner differs from relink")
                receipt["runner_sha256"] = power.digest(runner.read_bytes())
            result[target] = receipt
    return result, models


def check(build, nm, root):
    receipts, models = verify(build, nm, root)
    require((root / IMAGE).read_text() == image_source(models), "roots wrapper image differs")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image is not None:
        receipts, models = verify(options.build, "llvm-nm", ROOT)
        options.derive_image.write_text(image_source(models))
    else:
        receipts = check(options.build, "llvm-nm", ROOT)
    print(json.dumps(receipts, indent=2, sort_keys=True))
