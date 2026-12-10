#!/usr/bin/env python3
"""Bind staged exponentiation and its linked multiplication calls."""

import argparse
import json
import re
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_bls_fp_mul_linked_images as mul
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at, signed
from check_kzg_fr_inverse_linked_images import call_target, find_local, rv_local_target
from check_x25519_add_linked_images import macho_code_at, pe_code_at

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp_pow"
mul.LEAF = "crypto_bls_fp_mul_standard"
mul.LAYOUT = {"arm64": (183, 1824), "x86_64": (62, 2207), "riscv64": (243, 2474)}
IMAGE = "lean/Models/BlsFpPowStandardImage.lean"
SIZES = {"arm64": 0x1F8, "x86_64": 0x2FA, "riscv64": 0x1E0}
ONE_OFFSET = 56
ONE = (2**384 % mul.P).to_bytes(48, "little")
RV_BRANCHES = {
    0x98: "R_RISCV_BRANCH", 0xB8: "R_RISCV_BRANCH", 0xBE: "R_RISCV_BRANCH",
    0xE4: "R_RISCV_RVC_JUMP", 0x110: "R_RISCV_BRANCH",
    0x164: "R_RISCV_BRANCH", 0x1A0: "R_RISCV_BRANCH",
}
RV_ABSOLUTE_CALL = bytes.fromhex("97000000e7800000")
RV_LITERAL = bytes.fromhex("970e0000938e0e00")
CALL_COUNT = 6


def literal_references(instructions, entry, isa):
    result = []
    offset = 0
    for index, data in enumerate(instructions):
        word = int.from_bytes(data, "little")
        following = instructions[index + 1:index + 3]
        if isa == "x86_64" and data[:3] == bytes.fromhex("488d0d"):
            displacement, = struct.unpack_from("<i", data, 3)
            result.append((offset, entry + offset + len(data) + displacement))
        elif isa == "arm64" and len(data) == 4 and word & 0x9F00001F == 0x1000000B:
            require(following and following[0] == bytes.fromhex("6be10091"),
                    "ARM64 ADR must add the Montgomery-one record offset")
            displacement = signed(((word >> 5 & 0x7FFFF) << 2) | (word >> 29 & 3), 21)
            result.append((offset, entry + offset + displacement + ONE_OFFSET))
        elif isa == "riscv64" and len(data) == 4 and word & 0xFFF == 0xE97:
            require(len(following) == 2, "missing RV64 Montgomery-one address setup")
            addi, extra = (int.from_bytes(item, "little") for item in following)
            require(addi & 0xFFFFF == 0xE8E93 and extra == 0x038E8E93,
                    "RV64 AUIPC must use the paired ADDI and Montgomery-one offset")
            displacement = signed(word >> 12, 20) * 4096 + signed(addi >> 20, 12)
            result.append((offset, entry + offset + displacement + ONE_OFFSET))
        offset += len(data)
    require(len(result) == 2 and result[0][1] == result[1][1],
            "expected two references to the same Montgomery-one literal")
    return result


def data_at(path, os_name, isa, address, size):
    if os_name == "linux":
        return elf_executable_bytes(path, address, size)
    read = pe_code_at if os_name == "windows" else macho_code_at
    return read(path, isa, address, size, leaf=LEAF)


def inspect(path, os_name, isa, child_model, nm, objdump):
    length = SIZES[isa]
    entry = find_local(path, LEAF, nm, length if os_name == "linux" else None)
    raw = data_at(path, os_name, isa, entry, length)
    code = chunks(path, entry, raw, isa, objdump)
    child_code, constant_delta = child_model
    target, child = region(os_name, path, isa, mul.LEAF, len(b"".join(child_code)), nm)
    require(child == b"".join(child_code), f"{path}: multiplication implementation differs")
    branches = calls(code, entry, isa)
    require(len(branches) == CALL_COUNT and all(address == target for _, address in branches),
            f"{path}: FpPow must call the checked FpMul at all six sites")
    literals = literal_references(code, entry, isa)
    one = literals[0][1]
    require(data_at(path, os_name, isa, one, 48) == ONE,
            f"{path}: incorrect Montgomery-one record")
    if isa == "riscv64":
        elf_executable_bytes(path, entry + length, 2)
    return code, tuple(site for site, _ in branches), target - entry, one - entry


def local_symbols(obj, nm):
    symbols = {}
    for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines():
        fields = line.split()
        if len(fields) == 3 and re.fullmatch("[0-9a-fA-F]+", fields[0]):
            symbols[fields[2]] = int(fields[0], 16)
    return symbols


def verify_riscv(obj, code, raw, start, record, sites, symbols, relocations, literal_sites):
    source_calls = [site + index * 4 for index, site in enumerate(sites)]
    expected = [(site, kind) for site in source_calls for kind in ("R_RISCV_CALL_PLT", "R_RISCV_RELAX")]
    targets = {(site, kind): symbol for site, kind, symbol in relocations}
    patched = bytearray(code)

    def relaxed(offset):
        return offset - 4 * sum(site < offset for site in source_calls)

    for off, kind in RV_BRANCHES.items():
        expected.append((off, kind))
        linked = relaxed(off)
        target, width, mask = rv_local_target(code, linked, kind)
        name = targets.get((off, kind))
        require(name in symbols and relaxed(symbols[name] - start) == target,
                f"{obj}: incorrectly relocated local branch at {off:#x}")
        decoded = int.from_bytes(code[linked:linked + width], "little")
        require(raw[off:off + width] == (decoded & ~mask).to_bytes(width, "little"),
                f"{obj}: incorrect local branch placeholder")
        patched[linked:linked + width] = raw[off:off + width]

    source_literals = [0x3C, 0xC2]
    require([relaxed(off) for off in source_literals] == literal_sites,
            f"{obj}: unexpected linked Montgomery-one reference offsets")
    for source in source_literals:
        linked = relaxed(source)
        expected.extend([(source, "R_RISCV_PCREL_HI20"), (source, "R_RISCV_RELAX"),
                         (source + 4, "R_RISCV_PCREL_LO12_I"), (source + 4, "R_RISCV_RELAX")])
        require(symbols.get(targets.get((source, "R_RISCV_PCREL_HI20"))) == record and
                symbols.get(targets.get((source + 4, "R_RISCV_PCREL_LO12_I"))) == start + source,
                f"{obj}: incorrect linked Montgomery-one relocation targets")
        require(raw[source:source + 8] == RV_LITERAL, f"{obj}: wrong literal placeholder")
        patched[linked:linked + 8] = RV_LITERAL

    for source, linked in reversed(list(zip(source_calls, sites, strict=True))):
        require(targets.get((source, "R_RISCV_CALL_PLT")) == mul.LEAF and
                raw[source:source + 8] == RV_ABSOLUTE_CALL, f"{obj}: incorrect product call relocation")
        patched[linked:linked + 4] = RV_ABSOLUTE_CALL

    require(sorted((off, kind) for off, kind, _ in relocations) == sorted(expected),
            f"{obj}: unexpected RV64 exponentiation relocations")
    require(all(name == "*ABS*" for _, kind, name in relocations if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected relaxation relocation target")
    require(patched == raw, f"{obj}: object bytes differ outside checked relocations")


def verify_object(obj, os_name, isa, models, nm, objdump):
    instructions, sites, _, _ = models
    size = SIZES[isa] + (4 * CALL_COUNT if isa == "riscv64" else 0)
    start = find_local(obj, LEAF, nm, size if os_name == "linux" else None)
    section = "__text" if os_name == "macos" else ".text"
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[start:start + size]
    code = b"".join(instructions)
    literal_sites = [off for off, _ in literal_references(instructions, 0, isa)]
    relocations = relocs_at(obj, start, size, section, objdump)
    symbols = local_symbols(obj, nm)
    if isa == "riscv64":
        targets = {(off, kind): name for off, kind, name in relocations}
        records = [symbols.get(targets.get((off, "R_RISCV_PCREL_HI20"))) for off in (0x3c, 0xc2)]
    elif os_name == "macos" and isa == "x86_64":
        anchor = symbols.get("_" + mul.EXPORTED)
        require(anchor is not None, f"{obj}: missing Mach-O relocation anchor")
        records = [anchor + struct.unpack_from("<i", raw, site + 3)[0] - ONE_OFFSET
                   for site in literal_sites]
    else:
        source_chunks = chunks(obj, start, raw, isa, objdump)
        records = [address - ONE_OFFSET for _, address in literal_references(source_chunks, start, isa)]
    require(len(records) == 2 and records[0] is not None and records[0] == records[1],
            f"{obj}: literal references do not identify one record")
    record = records[0]
    require(text[record:record + len(mul.CONSTANT) + len(ONE)] == mul.CONSTANT + ONE,
            f"{obj}: incorrect object Montgomery record")
    if isa == "riscv64":
        verify_riscv(obj, code, raw, start, record, sites, local_symbols(obj, nm), relocations, literal_sites)
        return

    patched = bytearray(code)
    expected = []
    kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
            ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
            ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
    for site in sites:
        if kind:
            offset = site + (isa == "x86_64")
            expected.append((offset, kind, mul.LEAF))
            patched[site:site + (5 if isa == "x86_64" else 4)] = bytes.fromhex(
                "e800000000" if isa == "x86_64" else "00000094")
        else:
            require(call_target(raw, start, site, isa) == find_local(obj, mul.LEAF, nm),
                    f"{obj}: resolved multiplication call has wrong target")

    if os_name == "macos" and isa == "x86_64":
        symbol = "_" + mul.EXPORTED
        origin = local_symbols(obj, nm)[symbol]
        for site in literal_sites:
            expected.append((site + 3, "X86_64_RELOC_SIGNED", symbol))
            struct.pack_into("<i", patched, site + 3, record + ONE_OFFSET - origin)
    else:
        source_chunks = chunks(obj, start, raw, isa, objdump)
        require(all(address == record + ONE_OFFSET for _, address in literal_references(source_chunks, start, isa)),
                f"{obj}: resolved Montgomery-one literal has wrong target")
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected relocations {relocations}")
    require(patched == raw, f"{obj}: object bytes differ outside checked relocations")


def image_source(models):
    output = ["namespace Crypto.BlsFpPow.Standard"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, delta, one = models[isa]
        output.extend(["", f"def {name}CallSites : List Nat := {list(sites)}",
                       f"def {name}MulDelta : Int := {delta}",
                       f"def {name}OneDelta : Int := {one}",
                       f"def {name}Instructions : List (Array UInt8) := ["])
        lines = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in item) + "]" for item in code]
        output.extend([",\n".join(lines), "]"])
    return "\n".join(output + ["", "end Crypto.BlsFpPow.Standard", ""])


def verify(build, nm, objdump, lld, lld_link, ld64):
    child_receipts, child_models = mul.verify(build, nm, objdump, lld, lld_link, ld64)
    reports, models = {}, {}
    with TemporaryDirectory(prefix="bls-fp-pow-linked-") as temp:
        for isa in SIZES:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "windows", "macos"):
                target = f"{os_name}-{isa}"
                folder = build / target
                archive, member = folder / "libasm-crypto.a", folder / mul.MEMBER
                archive_bytes, member_bytes = archive.read_bytes(), member.read_bytes()
                require(BINDER.archive_object(archive_bytes, mul.MEMBER) == member_bytes,
                        f"{target}: built object differs from archive member")
                exported = ("_" if os_name == "macos" else "") + mul.EXPORTED
                indexed = BINDER.archive_binding(os_name, archive_bytes, member_bytes, exported.encode(), mul.MEMBER)
                image = Path(temp) / target
                relink(isa, os_name, archive, image, exported, lld, lld_link, ld64)
                binding = inspect(image, os_name, isa, child_models[isa], nm, objdump)
                require(models.setdefault(isa, binding) == binding, f"{target}: linked Power differs within ISA")
                verify_object(member, os_name, isa, binding, nm, objdump)
                code, sites, delta, one = binding
                record = {
                    "archive_member_entry": indexed, "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(member_bytes), "relink_sha256": BINDER.sha256(image.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites, "callee_delta": delta,
                    "one_delta": one, "one_sha256": BINDER.sha256(ONE), "fp_mul": child_receipts[target],
                }
                if os_name != "macos":
                    runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(runner, os_name, isa, child_models[isa], nm, objdump) == binding,
                            f"{target}: runner differs from the re-linked probe")
                    record["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                reports[target] = record
    return reports, models, child_models


def verify_accelerated(build, baseline, nm, objdump, lld, lld_link, ld64):
    # ARM accelerated archives reuse the exact ARM BLS member; x86 uses ADX.
    mul.LAYOUT = {"x86_64": (62, 2099)}
    child_receipts, child_models = mul.verify(build, nm, objdump, lld, lld_link, ld64, accelerated=True)
    models, reports = {}, {}
    with TemporaryDirectory(prefix="bls-fp-pow-standard-accelerated-") as temp:
        for isa in ("arm64", "x86_64"):
            for os_name in ("linux", "windows", "macos"):
                target = f"{os_name}-{isa}"
                folder = build / target
                member = "bls12381x.o" if isa == "x86_64" else "bls12381.o"
                archive = folder / "libasm-crypto-sha.a"
                obj = folder / member
                archive_bytes, member_bytes = archive.read_bytes(), obj.read_bytes()
                expected = (set(mul.CORE_OBJECTS) - {"sha256.o"}) | {"sha256x.o"}
                if isa == "x86_64":
                    expected = (expected - {"bls12381.o"}) | {"bls12381x.o"}
                names = subprocess.check_output(["llvm-ar", "t", str(archive)], text=True).splitlines()
                require(len(names) == len(expected) and set(names) == expected,
                        f"{target}: unexpected accelerated archive members")
                extracted = subprocess.check_output(["llvm-ar", "p", str(archive), member])
                require(extracted == member_bytes, f"{target}: accelerated archive member differs")
                exported = ("_" if os_name == "macos" else "") + mul.EXPORTED
                indexed = BINDER.archive_binding(os_name, archive_bytes, member_bytes, exported.encode(), member)
                image = Path(temp) / target
                relink(isa, os_name, archive, image, exported, lld, lld_link, ld64)
                child = child_models[isa] if isa == "x86_64" else baseline[2][isa]
                binding = inspect(image, os_name, isa, child, nm, objdump)
                require(models.setdefault(isa, binding) == binding,
                        f"{target}: accelerated power differs within ISA")
                if isa == "arm64":
                    require(binding == baseline[1][isa], f"{target}: ARM accelerated BLS differs")
                verify_object(obj, os_name, isa, binding, nm, objdump)
                if os_name != "macos":
                    runner = folder / ("runner-sha.exe" if os_name == "windows" else "runner-sha")
                    require(inspect(runner, os_name, isa, child, nm, objdump) == binding,
                            f"{target}: accelerated runner differs from linked probe")
                code, sites, delta, one = binding
                reports[target] = {"archive_member_entry": indexed,
                    "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(member_bytes),
                    "relink_sha256": BINDER.sha256(image.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites, "callee_delta": delta, "one_delta": one}
                if os_name != "macos":
                    reports[target]["runner_sha256"] = BINDER.sha256(runner.read_bytes())
    return reports, models


def accelerated_source(model):
    code, sites, delta, one = model
    lines = ["namespace Crypto.BlsFpPow.Standard", "",
             f"def x86ADXCallSites : List Nat := {list(sites)}",
             f"def x86ADXMulDelta : Int := {delta}", f"def x86ADXOneDelta : Int := {one}",
             "def x86ADXInstructions : List (Array UInt8) := ["]
    lines += [",\n".join("  #[" + ", ".join(f"0x{b:02x}" for b in insn) + "]" for insn in code),
              "]", "", "end Crypto.BlsFpPow.Standard", ""]
    return "\n".join(lines)

def check(build, nm, root):
    import check_bls_fp_mul_standard_images as staged_mul
    require(staged_mul.IMAGE.read_text() == staged_mul.extract(build),
            "staged multiplication images differ")
    mul.LEAF = "crypto_bls_fp_mul_standard"
    mul.LAYOUT = {"arm64": (183, 1824), "x86_64": (62, 2207), "riscv64": (243, 2474)}
    baseline = verify(build, nm, "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    fast, fast_models = verify_accelerated(build, baseline, nm, "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    require((root / IMAGE).read_text() == image_source(baseline[1]), "FpPow standard image differs")
    require((root / "lean/Models/BlsFpPowStandardADXImage.lean").read_text() == accelerated_source(fast_models["x86_64"]), "FpPow ADX image differs")
    return baseline[0] | {target + "-sha": data for target, data in fast.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    nm, objdump, lld, lld_link, ld64 = "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld"
    import check_bls_fp_mul_standard_images as staged_mul
    require(staged_mul.IMAGE.read_text() == staged_mul.extract(args.build),
            "staged multiplication images differ")
    mul.LAYOUT = {"arm64": (183, 1824), "x86_64": (62, 2207), "riscv64": (243, 2474)}
    baseline = verify(args.build, nm, objdump, lld, lld_link, ld64)
    fast_reports, fast_models = verify_accelerated(args.build, baseline, nm, objdump, lld, lld_link, ld64)
    outputs = {ROOT / IMAGE: image_source(baseline[1]),
               ROOT / "lean/Models/BlsFpPowStandardADXImage.lean": accelerated_source(fast_models["x86_64"])}
    for path, content in outputs.items():
        if args.generate:
            path.write_text(content)
        else:
            require(path.read_text() == content, f"{path}: image differs")
    print(json.dumps({"baseline": baseline[0], "accelerated": fast_reports}, indent=2, sort_keys=True))
