#!/usr/bin/env python3
"""Bind the canonical Fr inverse, its power loop, and both Montgomery calls."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
import check_kzg_fr_mul_linked_images as fr
from check_kzg_fr_from_digest_linked_images import check_callee, r2_bytes
from check_x25519_add_linked_images import archive_binding, macho_code_at, object_text, pe_code_at

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgFrInverseImage.lean"
INVERSE = "crypto_kzg_fr_inverse"
POWER = "crypto_kzg_fr_pow"
MULTIPLY = "crypto_kzg_fr_mul"
PUBLIC = "crypto_kzg_recover_cells_and_kzg_proofs"
MEMBER = "bls12381.o"
ONE = (2**256 % fr.P).to_bytes(32, "little")
EXPONENT = (fr.P - 2).to_bytes(32, "little")

# Inverse width, exponent load, inverse call; power width, one load, two multiply calls.
LAYOUT = {
    "arm64": ("arm64", (0x40, 0x1C, 0x20), (0xEC, 0x40, 0x88, 0xA8)),
    "x86_64": ("x86", (0x29, 0x0E, 0x15), (0x12E, 0x54, 0xAD, 0xD5)),
    "riscv64": ("riscv", (0x46, 0x1C, 0x24), (0xE8, 0x3A, 0x86, 0xA8)),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def find_local(path, name, nm, size=None):
    args = ["-anS"] if size is not None else ["-an"]
    found = []
    for line in subprocess.check_output([nm, *args, path], text=True).splitlines():
        columns = line.split()
        if columns and columns[-1].removeprefix("_") == name:
            require(len(columns) == (4 if size is not None else 3) and columns[-2] == "t",
                    f"{path}: {name} must be a unique local text symbol")
            if size is not None:
                require(int(columns[1], 16) == size, f"{path}: wrong symbol size for {name}")
            found.append(int(columns[0], 16))
    require(len(found) == 1, f"{path}: missing or duplicate {name}")
    return found[0]


def code_at(path, os_name, isa, address, size, leaf):
    if os_name == "linux":
        return fr.elf_executable_bytes(path, address, size)
    if os_name == "windows":
        return pe_code_at(path, isa, address, size, leaf=leaf)
    return macho_code_at(path, isa, address, size, leaf=leaf)


def call_target(code, base, site, isa):
    pc = base + site
    if isa == "x86_64":
        require(code[site] == 0xE8, "expected a direct rel32 call")
        return pc + 5 + int.from_bytes(code[site + 1:site + 5], "little", signed=True)
    word, = struct.unpack_from("<I", code, site)
    if isa == "arm64":
        require(word >> 26 == 0x25, "expected a direct BL")
        return pc + fr.signed(word & 0x3FFFFFF, 26) * 4
    require(word & 0xFFF == 0xEF, "expected a relaxed direct JAL ra")
    displacement = (word >> 31 << 20) | ((word >> 21 & 1023) << 1)
    displacement |= ((word >> 20 & 1) << 11) | (word & 0xFF000)
    return pc + fr.signed(displacement, 21)


def literal_pointer(code, base, site, isa, *, inverse):
    pc = base + site
    if isa == "x86_64":
        prefix = "488d15" if inverse else "488d0d"
        require(code[site:site + 3] == bytes.fromhex(prefix), "expected the exact RIP-relative literal load")
        return pc + 7 + int.from_bytes(code[site + 3:site + 7], "little", signed=True)
    word, = struct.unpack_from("<I", code, site)
    if isa == "arm64":
        destination = 2 if inverse else 11
        require(word & 0x9F00001F == 0x10000000 | destination, "expected the exact ADR literal load")
        address = pc + fr.signed(((word >> 5 & 0x7FFFF) << 2) | (word >> 29 & 3), 21)
        if not inverse:
            require(struct.unpack_from("<I", code, site + 4)[0] == 0x9100A16B, "expected ADD x11, x11, #40")
            address += 40
        return address
    upper, lower = struct.unpack_from("<II", code, site)
    destination = 12 if inverse else 29
    require(upper & 0xFFF == (destination << 7) | 0x17 and
            lower & 0xFFFFF == (destination << 15) | (destination << 7) | 0x13,
            "expected the exact AUIPC paired with ADDI")
    address = pc + fr.signed(upper >> 12, 20) * 4096 + fr.signed(lower >> 20, 12)
    if not inverse:
        require(struct.unpack_from("<I", code, site + 8)[0] == 0x028E8E93, "expected ADDI t4, t4, 40")
        address += 40
    return address


def rv_local_target(code, site, kind):
    if kind == "R_RISCV_BRANCH":
        word, = struct.unpack_from("<I", code, site)
        require(word & 0x7F == 0x63, "expected a RISC-V conditional branch")
        delta = ((word >> 31) << 12) | ((word >> 7 & 1) << 11)
        delta |= ((word >> 25 & 0x3F) << 5) | ((word >> 8 & 0xF) << 1)
        return site + fr.signed(delta, 13), 4, 0xFE000F80
    word, = struct.unpack_from("<H", code, site)
    require(word & 0xE003 == 0xA001, "expected a compressed direct jump")
    delta = ((word >> 12 & 1) << 11) | ((word >> 11 & 1) << 4) | ((word >> 9 & 3) << 8)
    delta |= ((word >> 8 & 1) << 10) | ((word >> 7 & 1) << 6) | ((word >> 6 & 1) << 7)
    delta |= ((word >> 3 & 7) << 1) | ((word >> 2 & 1) << 5)
    return site + fr.signed(delta, 12), 2, 0x1FFC


def rv_provenance(obj, name, code, raw, origin, pool, calls, symbols, relocations, record, inverse, *, branch_sites=None):
    call_sites = [site + 4 * i for i, (site, _) in enumerate(calls)]
    if branch_sites is None:
        branch_sites = {} if inverse else {
            0x74: "R_RISCV_BRANCH", 0x7A: "R_RISCV_BRANCH", 0x7E: "R_RISCV_RVC_JUMP",
        0xA2: "R_RISCV_BRANCH", 0xB6: "R_RISCV_BRANCH",
        }
    expected = [(pool, "R_RISCV_PCREL_HI20"), (pool, "R_RISCV_RELAX"),
                (pool + 4, "R_RISCV_PCREL_LO12_I"), (pool + 4, "R_RISCV_RELAX")]
    for site in call_sites:
        expected.extend([(site, "R_RISCV_CALL_PLT"), (site, "R_RISCV_RELAX")])
    expected.extend(branch_sites.items())
    require(sorted((off, kind) for off, kind, _ in relocations) == sorted(expected),
            f"{obj}: unexpected {name} RISC-V relocations")
    targets = {(off, kind): target for off, kind, target in relocations}
    require(all(target == "*ABS*" for _, kind, target in relocations if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected RISC-V relaxation target")
    require(symbols[targets[(pool, "R_RISCV_PCREL_HI20")]] == record + (104 if inverse else 0),
            f"{obj}: incorrect literal relocation record")
    require(symbols[targets[(pool + 4, "R_RISCV_PCREL_LO12_I")]] == origin + pool,
            f"{obj}: incorrect paired literal relocation")
    pool_placeholder = bytes.fromhex("1706000013060600" if inverse else "970e0000938e0e00")
    require(raw[pool:pool + 8] == pool_placeholder, f"{obj}: incorrect AUIPC/ADDI placeholder")
    candidate = bytearray(code)
    candidate[pool:pool + 8] = pool_placeholder
    for source, kind in branch_sites.items():
        def relaxed(offset):
            return offset - 4 * sum(call < offset for call in call_sites)
        target, width, mask = rv_local_target(code, relaxed(source), kind)
        require(target == relaxed(symbols[targets[(source, kind)]] - origin),
                f"{obj}: relocated internal branch reaches the wrong label")
        raw_word = int.from_bytes(raw[source:source + width], "little")
        linked_word = int.from_bytes(code[relaxed(source):relaxed(source) + width], "little")
        require(raw_word == (linked_word & ~mask), f"{obj}: invalid branch relocation placeholder")
        candidate[relaxed(source):relaxed(source) + width] = raw[source:source + width]
    call_placeholder = bytes.fromhex("97000000e7800000")
    for source, (site, target) in reversed(list(zip(call_sites, calls))):
        require(targets[(source, "R_RISCV_CALL_PLT")] == target and raw[source:source + 8] == call_placeholder,
                f"{obj}: wrong callable relocation or placeholder")
        candidate[site:site + 4] = call_placeholder
    require(candidate == raw, f"{obj}: {name} differs beyond validated RISC-V relocation sites")


def object_provenance(obj, os_name, isa, data, nm, objdump):
    _, (n, exponent, enter), (pn, one, square, times) = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    text = bytes(object_text(objdump, obj, section))
    record = text.find(fr.CONSTANT)
    require(record >= 0 and record == text.rfind(fr.CONSTANT), f"{obj}: ambiguous Fr scalar record")
    require(text[record + 40:record + 72] == ONE and text[record + 104:record + 136] == EXPONENT,
            f"{obj}: incorrect Montgomery one or r−2")
    symbols = {}
    for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines():
        columns = line.split()
        if len(columns) == 3 and re.fullmatch(r"[0-9a-fA-F]+", columns[0]):
            symbols[columns[-1]] = int(columns[0], 16)
    routines = [(INVERSE, data[1], n, exponent, [(enter, POWER)]),
                (POWER, data[3], pn, one, [(square, MULTIPLY), (times, MULTIPLY)])]
    for name, code, size, literal, calls in routines:
        raw_size = size + (4 * len(calls) if isa == "riscv64" else 0)
        origin = find_local(obj, name, nm, raw_size if os_name == "linux" else None)
        raw = text[origin:origin + raw_size]
        require(len(raw) == raw_size, f"{obj}: incomplete {name} symbol")
        relocs = fr.relocs_at(obj, origin, raw_size, section, objdump)
        inverse = name == INVERSE
        if isa == "riscv64":
            rv_provenance(obj, name, code, raw, origin, literal, calls, symbols, relocs, record, inverse)
            continue
        candidate = bytearray(code)
        expected = []
        kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
        signed_literal = os_name == "macos" and isa == "x86_64"
        for site, callee in calls:
            if kind:
                expected.append((site + (isa == "x86_64"), kind, callee))
                placeholder = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
                require(raw[site:site + len(placeholder)] == placeholder, f"{obj}: incorrect call placeholder")
                candidate[site:site + len(placeholder)] = placeholder
            else:
                require(call_target(raw, origin, site, isa) == find_local(obj, callee, nm),
                        f"{obj}: incorrect resolved object call")
        if signed_literal:
            expected.append((literal + 3, "X86_64_RELOC_SIGNED", "_" + PUBLIC))
            candidate[literal + 3:literal + 7] = raw[literal + 3:literal + 7]
        else:
            require(literal_pointer(raw, origin, literal, isa, inverse=inverse) ==
                    record + (104 if inverse else 40), f"{obj}: incorrect resolved object literal")
        require(sorted(relocs) == sorted(expected), f"{obj}: unexpected {name} relocations")
        require(candidate == raw, f"{obj}: {name} differs outside the checked relocation sites")


def linked(path, os_name, isa, nm, model):
    _, (n, literal, enter), (pn, one, square, times) = LAYOUT[isa]
    inverse = find_local(path, INVERSE, nm, n if os_name == "linux" else None)
    power = find_local(path, POWER, nm, pn if os_name == "linux" else None)
    multiply = find_local(path, MULTIPLY, nm)
    inverse_code = code_at(path, os_name, isa, inverse, n, INVERSE)
    power_code = code_at(path, os_name, isa, power, pn, POWER)
    require(call_target(inverse_code, inverse, enter, isa) == power, "inverse must call the exact FrPow entry")
    for site in (square, times):
        require(call_target(power_code, power, site, isa) == multiply, "FrPow must call the exact FrMul entry")
    check_callee(path, os_name, isa, multiply, model)
    exponent = literal_pointer(inverse_code, inverse, literal, isa, inverse=True)
    mont_one = literal_pointer(power_code, power, one, isa, inverse=False)
    modulus = multiply + model[1]
    require(exponent == modulus + 104 and mont_one == modulus + 40,
            "incorrect Fr modulus-record offsets for r−2 or Montgomery one")
    require(r2_bytes(path, os_name, isa, exponent) == EXPONENT, "incorrect linked r−2 exponent")
    require(r2_bytes(path, os_name, isa, mont_one) == ONE, "incorrect linked Montgomery one")
    return inverse, inverse_code, power, power_code, multiply, exponent, mont_one


def link_command(tool, os_name, isa, entry, executable, archive):
    if os_name == "linux":
        return [tool, f"--entry={entry}", "-Ttext=0x220000", "-o", executable, archive]
    if os_name == "windows":
        machine = "arm64" if isa == "arm64" else "x64"
        return [tool, f"/machine:{machine}", f"/entry:{entry}", "/subsystem:console",
                "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{executable}", archive]
    return [tool, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
            "-no_uuid", "-e", entry, "-u", entry, "-o", executable, archive]


def model_from_executable(data, executable, isa, objdump):
    inverse, inverse_code, power, power_code, multiply, exponent, mont_one = data
    return (fr.chunks(executable, inverse, inverse_code, isa, objdump),
            fr.chunks(executable, power, power_code, isa, objdump),
            power - inverse, multiply - power, exponent - inverse, mont_one - power)


def verify(build, nm, objdump, lld, lld_link, ld64):
    mul_receipts, mul_models = fr.verify(build, nm, objdump, lld, lld_link, ld64)
    models, receipts = {}, {}
    with TemporaryDirectory(prefix="fr-inverse-linked-") as temp:
        for os_name, tool in [("linux", lld), ("windows", lld_link), ("macos", ld64)]:
            for isa in (("arm64", "x86_64", "riscv64") if os_name == "linux" else ("arm64", "x86_64")):
                target = f"{os_name}-{isa}"
                folder = build / target
                archive = folder / "libasm-crypto.a"
                obj = (folder / MEMBER).read_bytes()
                raw_archive = archive.read_bytes()
                require(archive_object(raw_archive, MEMBER) == obj, f"{target}: archive member differs")
                public = "_" + PUBLIC if os_name == "macos" else PUBLIC
                member = archive_binding(os_name, raw_archive, obj, public.encode(), MEMBER)
                executable = Path(temp) / target
                subprocess.run(link_command(tool, os_name, isa, public, executable, archive), check=True)
                data = linked(executable, os_name, isa, nm, mul_models[isa])
                object_provenance(folder / MEMBER, os_name, isa, data, nm, objdump)
                candidate = model_from_executable(data, executable, isa, objdump)
                require(models.setdefault(isa, candidate) == candidate,
                        f"{target}: exact FrInverse or FrPow image differs within ISA")
                record = {
                    "archive_member_entry": member, "object_sha256": digest(obj),
                    "archive_sha256": digest(raw_archive), "relink_sha256": digest(executable.read_bytes()),
                    "inverse_instruction_sha256": digest(data[1]), "power_instruction_sha256": digest(data[3]),
                    "power_delta": candidate[2], "multiply_delta": candidate[3],
                    "exponent_delta": candidate[4], "one_delta": candidate[5],
                    "exponent_sha256": digest(EXPONENT), "one_sha256": digest(ONE), "multiply": mul_receipts[target],
                }
                if os_name != "macos":
                    runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                    native = linked(runner, os_name, isa, nm, mul_models[isa])
                    require(model_from_executable(native, runner, isa, objdump) == candidate,
                            f"{target}: runner differs from isolated relink")
                    record["runner_sha256"] = digest(runner.read_bytes())
                receipts[target] = record
    return receipts, models, mul_models


def image_source(models):
    contents = ["namespace Crypto.Kzg.FrInverse"]
    for isa, (prefix, (_, _, enter), (_, _, square, times)) in LAYOUT.items():
        inverse, power, pdelta, mdelta, exponent, one = models[isa]
        contents.extend(["", f"def {prefix}PowerDelta : Int := {pdelta}",
                         f"def {prefix}MultiplyDelta : Int := {mdelta}",
                         f"def {prefix}ExponentOffset : Nat := {exponent}",
                         f"def {prefix}OneOffset : Nat := {one}",
                         f"def {prefix}PowerCall : Nat := {enter}",
                         f"def {prefix}SquareCall : Nat := {square}",
                         f"def {prefix}MultiplyCall : Nat := {times}"])
        for name, code in [("Inverse", inverse), ("Power", power)]:
            contents.extend([f"def {prefix}{name}Instructions : List (Array UInt8) := [",
                            ",\n".join("  #[" + ", ".join(f"0x{b:02x}" for b in inst) + "]" for inst in code), "]"])
    return "\n".join(contents + ["", "end Crypto.Kzg.FrInverse", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    records, models, mul_models = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / fr.IMAGE).read_text() == fr.image_source(mul_models), "FrMul image differs")
    require((root / IMAGE).read_text() == image_source(models), "FrInverse and FrPow linked images differ")
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image:
        receipts, model, _ = verify(options.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        options.derive_image.write_text(image_source(model))
    else:
        receipts = check(options.build, "llvm-nm", ROOT)
    print(json.dumps(receipts, indent=2, sort_keys=True))
