#!/usr/bin/env python3
"""Bind the BLS Fp sqrt wrapper, fixed exponent and exact Pow/Mul targets."""

import argparse
import json
import struct
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
import check_bls_fp_mul_linked_images as mul
import check_bls_fp_pow_linked_images as pow_image
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at, signed
from check_kzg_fr_inverse_linked_images import call_target, find_local, rv_local_target

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp_sqrt"
IMAGE = Path("lean/Models/BlsFpSqrtImage.lean")
SIZES = {"arm64": 0x108, "x86_64": 0x12F, "riscv64": 0xB8}
EXPONENT = ((mul.P + 1) // 4).to_bytes(48, "little")
CALLEES = (pow_image.LEAF, mul.LEAF)
RV_LITERAL = bytes.fromhex("1706000013060600")


def exponent_reference(code, entry, isa):
    references = []
    offset = 0
    for index, data in enumerate(code):
        word = int.from_bytes(data, "little")
        if isa == "x86_64" and data[:3] == bytes.fromhex("488d15"):
            displacement, = struct.unpack_from("<i", data, 3)
            references.append((offset, entry + offset + len(data) + displacement))
        elif isa == "arm64" and len(data) == 4 and word & 0x9F00001F == 0x10000002:
            displacement = signed(((word >> 5 & 0x7FFFF) << 2) | (word >> 29 & 3), 21)
            references.append((offset, entry + offset + displacement))
        elif isa == "riscv64" and len(data) == 4 and word & 0xFFF == 0x617:
            require(index + 1 < len(code), "missing square-root exponent address suffix")
            addi = int.from_bytes(code[index + 1], "little")
            require(addi & 0xFFFFF == 0x60613, "incorrect square-root exponent address suffix")
            displacement = signed(word >> 12, 20) * 4096 + signed(addi >> 20, 12)
            references.append((offset, entry + offset + displacement))
        offset += len(data)
    require(len(references) == 1, "expected one square-root exponent reference")
    return references[0]


def inspect(path, os_name, isa, children, nm, objdump):
    size = SIZES[isa]
    entry = find_local(path, LEAF, nm, size if os_name == "linux" else None)
    raw = pow_image.data_at(path, os_name, isa, entry, size)
    code = chunks(path, entry, raw, isa, objdump)
    targets = []
    for name, checked in zip(CALLEES, children, strict=True):
        address, found = region(os_name, path, isa, name, len(checked), nm)
        require(found == checked, f"{path}: bytes of linked {name} differ")
        targets.append(address)
    branches = calls(code, entry, isa)
    require([address for _, address in branches] == targets, f"{path}: unexpected Pow/Mul targets")
    literal_site, literal = exponent_reference(code, entry, isa)
    require(pow_image.data_at(path, os_name, isa, literal, len(EXPONENT)) == EXPONENT,
            f"{path}: invalid (p+1)/4 constant")
    if isa == "riscv64":
        elf_executable_bytes(path, entry + size, 2)
    return code, tuple(site for site, _ in branches), tuple(x - entry for x in targets), literal_site, literal - entry


def verify_riscv(obj, raw, linked, start, exponent, symbols, relocations, sites, literal_site):
    source_sites = [0x2A, 0x38]
    require(tuple(sites) == (0x2A, 0x34) and literal_site == 0x22,
            f"{obj}: RV64 relaxation differs")
    targets = {(off, kind): name for off, kind, name in relocations}
    expected = [(0x22, "R_RISCV_PCREL_HI20"), (0x22, "R_RISCV_RELAX"),
                (0x26, "R_RISCV_PCREL_LO12_I"), (0x26, "R_RISCV_RELAX"), (0x64, "R_RISCV_BRANCH")]
    for off in source_sites:
        expected += [(off, "R_RISCV_CALL_PLT"), (off, "R_RISCV_RELAX")]
    require(sorted(targets) == sorted(expected) and len(targets) == len(relocations),
            f"{obj}: unexpected RV64 relocations {relocations}")
    require(all(name == "*ABS*" for _, kind, name in relocations if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected relaxation relocation")
    require(symbols.get(targets[(0x22, "R_RISCV_PCREL_HI20")]) == exponent and
            symbols.get(targets[(0x26, "R_RISCV_PCREL_LO12_I")]) == start + 0x22,
            f"{obj}: incorrect exponent relocations")
    require(symbols.get(targets[(0x64, "R_RISCV_BRANCH")]) == start + 0xA0,
            f"{obj}: wrong status branch target")
    require(raw[0x22:0x2A] == RV_LITERAL and raw[0x64:0x68] == bytes.fromhex("63900200"),
            f"{obj}: unexpected RV64 exponent or branch placeholders")
    require(rv_local_target(linked, 0x5C, "R_RISCV_BRANCH")[0] == 0x98,
            f"{obj}: linked status branch differs")
    patched = bytearray(linked)
    patched[0x22:0x2A] = RV_LITERAL
    patched[0x5C:0x60] = raw[0x64:0x68]
    for off, linked_off, target in reversed(list(zip(source_sites, sites, CALLEES, strict=True))):
        require(targets[(off, "R_RISCV_CALL_PLT")] == target and
                raw[off:off + 8] == pow_image.RV_ABSOLUTE_CALL, f"{obj}: invalid relocation for {target}")
        patched[linked_off:linked_off + 4] = pow_image.RV_ABSOLUTE_CALL
    require(patched == raw, f"{obj}: RV64 object bytes differ outside checked relocations")


def verify_object(obj, os_name, isa, model, nm, objdump):
    instructions, sites, _, literal_site, _ = model
    size = SIZES[isa] + (8 if isa == "riscv64" else 0)
    start = find_local(obj, LEAF, nm, size if os_name == "linux" else None)
    section = "__text" if os_name == "macos" else ".text"
    text = bytes(BINDER.object_text(objdump, obj, section))
    exponent = text.find(EXPONENT)
    require(exponent >= 0 and exponent == text.rfind(EXPONENT), f"{obj}: expected one fixed square-root exponent")
    raw = text[start:start + size]
    linked = b"".join(instructions)
    relocations = relocs_at(obj, start, size, section, objdump)
    if isa == "riscv64":
        verify_riscv(obj, raw, linked, start, exponent, pow_image.local_symbols(obj, nm),
                     relocations, sites, literal_site)
        return
    patched = bytearray(linked)
    expected = []
    kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
            ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
            ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
    for site, name in zip(sites, CALLEES, strict=True):
        if kind:
            expected.append((site + (isa == "x86_64"), kind, name))
            placeholder = bytes.fromhex("e800000000" if isa == "x86_64" else "00000094")
            patched[site:site + len(placeholder)] = placeholder
        else:
            require(call_target(raw, start, site, isa) == find_local(obj, name, nm),
                    f"{obj}: resolved child target differs")
    if os_name == "macos" and isa == "x86_64":
        symbol = "_" + mul.EXPORTED
        origin = pow_image.local_symbols(obj, nm)[symbol]
        expected.append((literal_site + 3, "X86_64_RELOC_SIGNED", symbol))
        struct.pack_into("<i", patched, literal_site + 3, exponent - origin)
    else:
        source = chunks(obj, start, raw, isa, objdump)
        require(exponent_reference(source, start, isa) == (literal_site, exponent),
                f"{obj}: resolved exponent differs")
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected relocations {relocations}")
    require(patched == raw, f"{obj}: object bytes differ outside checked relocations")


def image_source(models):
    lines = ["namespace Crypto.BlsFpSqrt", "", "def exponentBytes : Array UInt8 := #["]
    rows = [EXPONENT[offset:offset + 12] for offset in range(0, len(EXPONENT), 12)]
    lines.append(",\n".join("  " + ", ".join(f"0x{byte:02x}" for byte in row) for row in rows))
    lines.extend(["]", ""])
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, calls_at, (pow_delta, mul_delta), literal_site, exponent_delta = models[isa]
        lines.extend([f"def {name}CallSites : List Nat := {list(calls_at)}",
                      f"def {name}PowDelta : Int := {pow_delta}",
                      f"def {name}MulDelta : Int := {mul_delta}",
                      f"def {name}ExponentSite : Nat := {literal_site}",
                      f"def {name}ExponentDelta : Nat := {exponent_delta}",
                      f"def {name}Instructions : List (Array UInt8) := ["])
        lines.append(",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in x) + "]" for x in code))
        lines.extend(["]", ""])
    return "\n".join(lines + ["end Crypto.BlsFpSqrt", ""])


def verify(build, nm, objdump, lld, lld_link, ld64):
    child_reports, power, product = pow_image.verify(build, nm, objdump, lld, lld_link, ld64)
    reports, models = {}, {}
    with TemporaryDirectory(prefix="bls-fp-sqrt-linked-") as temp:
        for isa in SIZES:
            children = tuple(b"".join(m[isa][0]) for m in (power, product))
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "windows", "macos"):
                target = f"{os_name}-{isa}"
                folder = build / target
                archive, obj = folder / "libasm-crypto.a", folder / mul.MEMBER
                archived, built = archive.read_bytes(), obj.read_bytes()
                require(BINDER.archive_object(archived, mul.MEMBER) == built,
                        f"{target}: built object differs from archive member")
                exported = ("_" if os_name == "macos" else "") + mul.EXPORTED
                indexed = BINDER.archive_binding(os_name, archived, built, exported.encode(), mul.MEMBER)
                probe = Path(temp) / target
                relink(isa, os_name, archive, probe, exported, lld, lld_link, ld64)
                binding = inspect(probe, os_name, isa, children, nm, objdump)
                require(models.setdefault(isa, binding) == binding, f"{target}: wrapper differs within ISA")
                verify_object(obj, os_name, isa, binding, nm, objdump)
                code, sites, deltas, exponent_site, exponent_delta = binding
                report = {"archive_member_entry": indexed, "archive_sha256": BINDER.sha256(archived),
                          "object_sha256": BINDER.sha256(built), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                          "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites, "callee_deltas": deltas,
                          "exponent_site": exponent_site, "exponent_delta": exponent_delta,
                          "exponent_sha256": BINDER.sha256(EXPONENT), "fp_pow": child_reports[target]}
                if os_name != "macos":
                    runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(runner, os_name, isa, children, nm, objdump) == binding,
                            f"{target}: linked runner differs from probe")
                    report["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                reports[target] = report
    return reports, models


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    reports, models = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / IMAGE).read_text() == image_source(models), "Lean square-root image differs from checked targets")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        result, model = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        args.generate.write_text(image_source(model))
    else:
        result = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(result, indent=2, sort_keys=True))
