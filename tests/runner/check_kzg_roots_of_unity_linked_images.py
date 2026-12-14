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
from check_arm64_artifacts import require
import check_kzg_fr_pow_linked_images as power
from check_kzg_fr_inverse_linked_images import code_at, digest, find_local, link_command, rv_local_target
import check_kzg_fr_from_u64_linked_images as u64
import check_kzg_fr_mul_linked_images as fr
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgRootsOfUnityQualifiedImage.lean"
WRAPPER = "crypto_kzg_roots_of_unity"
CALLEES = (u64.WRAPPER, power.POWER, power.MULTIPLY)
EXPONENT = (fr.P - 1).to_bytes(32, "little")
GENERATOR = (7).to_bytes(8, "little")
X86_GENERATOR_SITE = 0x56
X86_GENERATOR_FROM_POWER = 0x178
RISCV_RETURN_SUFFIX = bytes.fromhex("1300")
LAYOUT = {
    "arm64": ("arm64", 0xfc, (0x84, 0x94, 0xcc), (0x38, 0x98)),
    "x86_64": ("x86", 0xd8, (0x60, 0x71, 0xbc), ((0x18, 0x1f, 0x26, 0x2d), 0x76)),
    "riscv64": ("riscv", 0xf4, (0x8a, 0x94, 0xcc), (0x3a, 0x98)),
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



def x86_generator_pointer(code, pc, anchor=0):
    site = X86_GENERATOR_SITE
    require(code[site:site + 3] == bytes.fromhex("488d3d"), "expected LEA generator into rdi")
    return pc + site + 7 + int.from_bytes(code[site + 3:site + 7], "little", signed=True) + anchor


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
    local = {0x2a: "R_RISCV_BRANCH", 0x30: "R_RISCV_RVC_JUMP",
             0xc4: "R_RISCV_BRANCH", 0xde: "R_RISCV_RVC_JUMP"}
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
        target, width, mask = rv_local_target(code, offset, kind)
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
    origin = find_local(obj, WRAPPER, nm, original_size if os_name == "linux" else None)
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
            require(power.call_target(original, origin, site, isa) == find_local(obj, callee, nm),
                    f"{obj}: resolved call reaches wrong callee")
    if os_name == "macos" and isa == "x86_64":
        for site in (*exp, one):
            wanted.append((site + 3, "X86_64_RELOC_SIGNED", "_" + power.PUBLIC))
            candidate[site + 3:site + 7] = original[site + 3:site + 7]
    else:
        require(pools(original, origin, isa) == (record + 136, record + 40), f"{obj}: incorrect resolved pools")
    if isa == "x86_64":
        at = find_local(obj, power.POWER, nm) + X86_GENERATOR_FROM_POWER
        require(text[at:at + 8] == GENERATOR, f"{obj}: incorrect generator bytes")
        if os_name == "macos":
            inverse = find_local(obj, "crypto_kzg_fr_inverse", nm)
            site = X86_GENERATOR_SITE + 3
            wanted.append((site, "X86_64_RELOC_SIGNED", "crypto_kzg_fr_inverse"))
            require(x86_generator_pointer(original, 0, inverse - X86_GENERATOR_SITE - 7) == at,
                    f"{obj}: incorrect generator relocation addend")
            candidate[site:site + 4] = original[site:site + 4]
        else:
            require(x86_generator_pointer(original, origin) == at, f"{obj}: incorrect generator address")
    require(sorted(wanted) == sorted(relocations), f"{obj}: unexpected object relocations")
    require(candidate == original, f"{obj}: roots instructions differ outside checked relocations")


def linked(path, os_name, isa, nm, objdump, mul_model):
    _, size, calls, _ = LAYOUT[isa]
    entry = find_local(path, WRAPPER, nm, size if os_name == "linux" else None)
    code = code_at(path, os_name, isa, entry, size, WRAPPER)
    u64_entry, _, delta = u64.check_linked(path, os_name, isa, nm)
    power_link = power.linked(path, os_name, isa, nm, mul_model)
    targets = (u64_entry, power_link[0], power_link[0] + power_link[2])
    require(u64_entry + delta == targets[2], "u64 conversion and FrPow use different FrMul entry points")
    for site, target, name in zip(calls, targets, CALLEES):
        require(power.call_target(code, entry, site, isa) == target, f"{path}: incorrect {name} call")
    e, one = pools(code, entry, isa)
    record = targets[2] + mul_model[1]
    require((e, one) == (record + 136, record + 40), f"{path}: incorrect scalar record offsets")
    require(u64.r2_bytes(path, os_name, isa, e) == EXPONENT and
            u64.r2_bytes(path, os_name, isa, one) == power.ONE, f"{path}: incorrect scalar literals")
    if isa == "x86_64":
        address = x86_generator_pointer(code, entry)
        require(address == targets[1] + X86_GENERATOR_FROM_POWER
                and u64.r2_bytes(path, os_name, isa, address)[:8] == GENERATOR,
                f"{path}: incorrect linked generator literal")
    if isa == "riscv64":
        require(fr.elf_executable_bytes(path, entry + size, len(RISCV_RETURN_SUFFIX)) == RISCV_RETURN_SUFFIX,
                f"{path}: incorrect bytes after compressed return")
    chunks = fr.chunks(path, entry, code, isa, objdump)
    return code, (chunks, *(address - entry for address in (*targets, e, one)))


PRODUCTION_CALLERS = {
    "crypto_kzg_eval_to_coeff": (4096,),
    "crypto_kzg_extended_cells": (8192,),
    "crypto_kzg_domain": (4096,),
    "crypto_kzg_fk20": (128,),
    "crypto_kzg_interpolate": (64,),
    "crypto_kzg_verify_cell_kzg_proof_batch": (8192,),
    "crypto_kzg_recover_cells_and_kzg_proofs": (8192, 128),
}


def rv_order_address(caller, pc, setup):
    # Interpolation retains the order pointer in s5 for use after the call.
    if caller == "crypto_kzg_interpolate":
        move, upper, lower, to_arg = struct.unpack("<HIIH", setup)
        require(move == 0x85aa and upper & 0xfff == 0xa97 and
                lower & 0xfffff == 0xa8a93 and to_arg == 0x8556,
                "invalid RV interpolation roots arguments")
    else:
        move, upper, lower = struct.unpack("<HII", setup)
        require(move == 0x85aa and upper & 0xfff == 0x517 and lower & 0xfffff == 0x50513,
                "invalid RV roots arguments")
    auipc = pc - len(setup) + 2
    return auipc + fr.signed(upper >> 12, 20) * 4096 + fr.signed(lower >> 20, 12)


def linked_production_callers(executable, isa, nm, objdump):
    _, size, _, _ = LAYOUT[isa]
    roots = find_local(executable, WRAPPER, nm, size)
    requested = ",".join(PRODUCTION_CALLERS)
    listing = subprocess.check_output([objdump, "-d", f"--disassemble-symbols={requested}", executable], text=True)
    checked = {caller: [] for caller in PRODUCTION_CALLERS}
    caller = None
    for line in listing.splitlines():
        heading = re.fullmatch(r"[0-9a-f]+ <([^>]+)>:", line)
        if heading:
            caller = heading[1]
        site = re.match(r"^\s*([0-9a-f]+):.*<crypto_kzg_roots_of_unity>$", line)
        if not site:
            continue
        require(caller in checked, f"{executable}: unexpected roots caller {caller}")
        pc = int(site[1], 16)
        read = lambda address, count: fr.elf_executable_bytes(executable, address, count)
        if isa == "x86_64":
            setup = read(pc - 10, 10)
            require(setup[:6] == bytes.fromhex("4889fe488d3d"), f"{executable}: invalid x86 roots arguments")
            literal = pc + int.from_bytes(setup[6:], "little", signed=True)
            call = read(pc, 5)
        elif isa == "arm64":
            move, adr = struct.unpack("<II", read(pc - 8, 8))
            require(move == 0xaa0003e1 and adr & 0x9f00001f == 0x10000000,
                    f"{executable}: invalid ARM roots arguments")
            literal = pc - 4 + fr.signed(((adr >> 5 & 0x7ffff) << 2) | (adr >> 29 & 3), 21)
            call = read(pc, 4)
        else:
            length = 12 if caller == "crypto_kzg_interpolate" else 10
            literal = rv_order_address(caller, pc, read(pc - length, length))
            call = read(pc, 4)
        require(power.call_target(call, pc, 0, isa) == roots and literal % 8 == 0,
                f"{executable}: incorrect roots entry or misaligned order")
        checked[caller].append(int.from_bytes(read(literal, 8), "little"))
    require({caller: tuple(orders) for caller, orders in checked.items()} == PRODUCTION_CALLERS,
            f"{executable}: incorrect roots call sites or order buffers")
    return checked


def image_source(models):
    output = ["namespace Crypto.Kzg.RootsOfUnity.Qualified"]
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
    x86_generator_delta = models["x86_64"][2] + X86_GENERATOR_FROM_POWER
    riscv_suffix = ", ".join(f"0x{byte:02x}" for byte in RISCV_RETURN_SUFFIX)
    output += ["", f"def x86GeneratorDelta : Int := {x86_generator_delta}",
               f"def riscvReturnSuffix : Array UInt8 := #[{riscv_suffix}]"]
    return "\n".join(output + ["", "end Crypto.Kzg.RootsOfUnity.Qualified", ""])


def verify(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    power_receipts, power_models, mul_models = power.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / power.IMAGE).read_text() == power.image_source(power_models), "FrPow image differs")
    require((root / fr.IMAGE).read_text() == fr.image_source(mul_models), "FrMul image differs")
    u64_receipts, u64_models, _ = u64.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / u64.IMAGE).read_text() == u64.image_source(u64_models), "FrFromU64 image differs")
    result, models = {}, {}
    with TemporaryDirectory(prefix="kzg-roots-linked-") as tmp:
        for target in power_receipts:
            os_name, isa = target.removesuffix("-sha").split("-", 1)
            variant = "-sha" if target.endswith("-sha") else ""
            member_name = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
            tool = {"linux": lld, "windows": lld_link, "macos": ld64}[os_name]
            folder = build / f"{os_name}-{isa}"
            archive = folder / f"libasm-crypto{variant}.a"
            obj = folder / member_name
            raw = archive.read_bytes()
            object_raw = obj.read_bytes()
            public = "_" + power.PUBLIC if os_name == "macos" else power.PUBLIC
            member = archive_binding(os_name, raw, object_raw, public.encode(), member_name)
            executable = Path(tmp) / target
            subprocess.run(link_command(tool, os_name, isa, public, executable, archive), check=True)
            code, image = linked(executable, os_name, isa, nm, objdump, mul_models[isa])
            require(models.setdefault(isa, image) == image, f"{target}: roots image differs within its ISA")
            provenance(obj, os_name, isa, code, nm, objdump)
            receipt = {"archive_member_entry": member, "archive_sha256": digest(raw),
                       "object_sha256": digest(object_raw), "relink_sha256": digest(executable.read_bytes()),
                       "instruction_sha256": digest(code), "montgomery_one_sha256": digest(power.ONE),
                       "modulus_minus_one_sha256": digest(EXPONENT), "callees_power": power_receipts[target],
                       "callee_from_u64": u64_receipts[target]}
            if os_name != "macos":
                runner = folder / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
                require(linked(runner, os_name, isa, nm, objdump, mul_models[isa])[1] == image,
                        f"{target}: runner differs from relink")
                receipt["runner_sha256"] = digest(runner.read_bytes())
                if os_name == "linux":
                    receipt["runner_production_callers"] = linked_production_callers(runner, isa, nm, objdump)
            if isa == "riscv64":
                receipt["return_fetch_suffix"] = RISCV_RETURN_SUFFIX.hex()
            if isa == "x86_64":
                receipt["generator_sha256"] = digest(GENERATOR)
            result[target] = receipt
    return result, models


def check(build, nm, root):
    receipts, models = verify(build, nm, root)
    require((root / IMAGE).read_text() == image_source(models), "roots wrapper image differs")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--verifier-root", type=Path, default=ROOT)
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image is not None:
        receipts, models = verify(options.build, "llvm-nm", options.verifier_root)
        options.derive_image.write_text(image_source(models))
    else:
        receipts = check(options.build, "llvm-nm", options.verifier_root)
    print(json.dumps(receipts, indent=2, sort_keys=True))
