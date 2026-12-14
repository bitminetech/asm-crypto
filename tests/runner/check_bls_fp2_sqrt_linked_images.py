#!/usr/bin/env python3
"""Bind Fp2 square root, its two public constants and its exact field callees."""
import argparse
import json
from pathlib import Path
import struct
import sys
import subprocess
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_bls_fp_add_standard_linked_images as addition
import check_bls_fp_inverse_linked_images as inverse
import check_bls_fp_mul_standard_images as multiply
import check_bls_fp_pow_linked_images as power
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at, signed
from check_kzg_fr_inverse_linked_images import find_local, rv_local_target

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp2_sqrt"
IMAGE = Path("lean/Models/BlsFp2SqrtImage.lean")
SIZES = {"arm64": 0x1FC, "x86_64": 0x2D7, "riscv64": 0x16E}
CHILDREN = (
    (multiply, "Mul", {isa: length for isa, (_, length) in multiply.LAYOUT.items()}),
    (addition, "Add", {isa: length for isa, (_, length) in addition.LAYOUT.items()}),
    (power, "Power", {"arm64": 0x1F8, "x86_64": 0x2FA, "riscv64": 0x1E0}),
    (inverse, "Inverse", inverse.SIZES),
)
CALLS = (multiply, multiply, addition, power, multiply, addition,
         multiply, power, multiply, addition, inverse, multiply)
CONSTANTS = (
    (((multiply.binder.P + 1) // 4).to_bytes(48, "little"), "Exponent"),
    ((((multiply.binder.P + 1) // 2) * 2**384 % multiply.binder.P).to_bytes(48, "little"), "Half"),
)
REGISTERS = {"arm64": (23, 1), "x86_64": (14, 6), "riscv64": (21, 11)}


CALLERS = {
    "crypto_bls_g2_uncompress": (1, {"arm64": 0x314, "x86_64": 0x5DA, "riscv64": 0x230}),
    "crypto_bls_simple_swu": (2, {"arm64": 0x2AC, "x86_64": 0x4B5, "riscv64": 0x1EA}),
}
# Two argument moves and the linked call. HU_Z and HU_Y are at stack offsets
# 192 and 96. SW_GX and SW_Y are at 384 and 576, each with a 96-byte extent.
CALLER_SETUP = {
    "arm64": {
        "crypto_bls_g2_uncompress": [(464, "e0030391e183019164faff97")],
        "crypto_bls_simple_swu": [(404, "e0030691e103099123f8ff97"), (448, "e0030691e103099118f8ff97")],
    },
    "riscv64": {
        "crypto_bls_g2_uncompress": [(376, "88018c10eff08faa")],
        "crypto_bls_simple_swu": [(274, "08038c04efe0ff9d"), (302, "08038c04efe03f9c")],
    },
    "x86_64": {
        "crypto_bls_g2_uncompress": [(761, "488dbc24c0000000488d742460e8d2d5ffff")],
        "crypto_bls_simple_swu": [(648, "488dbc2480010000488db42440020000e8b3c8ffff"),
                                  (721, "488dbc2480010000488db42440020000e86ac8ffff")],
    },
}


def public_call_sites(path, os_name, isa, entry, nm, objdump):
    result = {}
    for name, (expected_count, sizes) in CALLERS.items():
        caller, raw = region(os_name, path, isa, name, sizes[isa], nm)
        code = chunks(path, caller, raw, isa, objdump)
        actual_calls = {offset for offset, dest in calls(code, caller, isa) if dest == entry}
        require(len(actual_calls) == expected_count, f"{path}: unexpected number of {name} calls to {LEAF}")
        result[name] = []
        offset = 0
        for index, instruction in enumerate(code):
            if offset in actual_calls:
                require(index >= 2, f"{path}: incomplete {name} argument setup")
                result[name].append((offset, b"".join(code[index - 2:index + 1]).hex()))
            offset += len(instruction)
    return result


def literal_positions(code, entry, isa):
    """Recognize the exact public address forms in the wrapper."""
    result = []
    offset = 0
    registers = REGISTERS[isa]
    for i, instruction in enumerate(code):
        word = int.from_bytes(instruction, "little")
        address = None
        if isa == "arm64" and len(instruction) == 4 and word & 0x9F000000 == 0x10000000:
            register = word & 31
            immed = ((word >> 5 & 0x7FFFF) << 2) | (word >> 29 & 3)
            address = entry + offset + signed(immed, 21)
        elif isa == "x86_64" and instruction[:3] in (b"\x4c\x8d\x35", b"\x48\x8d\x35"):
            register = 14 if instruction[0] == 0x4C else 6
            address = entry + offset + len(instruction) + struct.unpack_from("<i", instruction, 3)[0]
        elif isa == "riscv64" and len(instruction) == 4 and word & 0x7F == 0x17:
            register = (word >> 7) & 31
            require(i + 1 < len(code), "short RISC-V literal pair")
            suffix = int.from_bytes(code[i + 1], "little")
            require(len(code[i + 1]) == 4 and suffix & 0xFFFFF == (register << 15) | (register << 7) | 0x13,
                    "RISC-V literal register or ADDI differs")
            address = entry + offset + (signed(word >> 12, 20) << 12) + signed(suffix >> 20, 12)
        if address is not None:
            require(register in registers, "unexpected linked literal register")
            result.append((register, offset, address))
        offset += len(instruction)
    require(tuple(register for register, _, _ in result) == registers, "expected two ordered constant references")
    return [(site, address) for _, site, address in result]


def inspect(path, os_name, isa, checked, nm, objdump, adx=False):
    address, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = chunks(path, address, raw, isa, objdump)
    addresses = {}
    for child, _, lengths in CHILDREN:
        width = multiply.ACCELERATED_LAYOUT[isa][1] if adx and child == multiply else lengths[isa]
        entry, data = region(os_name, path, isa, child.LEAF, width, nm)
        require(BINDER.sha256(data) == checked[child]["code_sha256"], f"{path}: {child.LEAF} differs")
        addresses[child] = entry
    outgoing = calls(code, address, isa)
    require([target for _, target in outgoing] == [addresses[child] for child in CALLS],
            f"{path}: ordered Fp2-sqrt child calls differ")
    constants = literal_positions(code, address, isa)
    for (_, at), (expected, name) in zip(constants, CONSTANTS, strict=True):
        require(power.data_at(path, os_name, isa, at, len(expected)) == expected, f"{path}: {name} differs")
    if isa == "riscv64":
        require(elf_executable_bytes(path, address + SIZES[isa], 2) == b"\x01\x00",
                f"{path}: unexpected return fetch suffix")
    require(public_call_sites(path, os_name, isa, address, nm, objdump) == CALLER_SETUP[isa],
            f"{path}: production Fp2 square root caller setup differs")
    return (code, [site for site, _ in outgoing], [addresses[child] - address for child, _, _ in CHILDREN],
            [(site, target - address) for site, target in constants])


def compressed_branch_target(code, offset):
    word = struct.unpack_from("<H", code, offset)[0]
    require(word & 0xC003 == 0xC001, "expected C.BEQZ or C.BNEZ")
    disp = ((word >> 12 & 1) << 8) | ((word >> 10 & 3) << 3) | ((word >> 5 & 3) << 6)
    disp |= ((word >> 3 & 3) << 1) | ((word >> 2 & 1) << 5)
    return offset + signed(disp, 9), 2, 0x1C7C


def verify_riscv_object(obj, start, raw, text, model, symbols, relocs):
    code, sites, _, literals = model
    linked = b"".join(code)
    patched = bytearray(linked)
    source_calls = [site + 4 * i for i, site in enumerate(sites)]
    targets = {(offset, kind): name for offset, kind, name in relocs}
    require(len(targets) == len(relocs), f"{obj}: duplicate RV64 relocations")
    expected = set()
    for i, (site, child) in enumerate(zip(source_calls, CALLS, strict=True)):
        require(targets.get((site, "R_RISCV_CALL_PLT")) == child.LEAF, f"{obj}: incorrect child relocation")
        expected.update(((site, "R_RISCV_CALL_PLT"), (site, "R_RISCV_RELAX")))
        require(raw[site:site + 8] == power.RV_ABSOLUTE_CALL, f"{obj}: wrong call placeholder")
    for (offset, _), (data, _) in zip(literals, CONSTANTS, strict=True):
        source = offset + 4 * sum(site < offset for site in sites)
        hi = (source, "R_RISCV_PCREL_HI20")
        lo = (source + 4, "R_RISCV_PCREL_LO12_I")
        expected.update((hi, lo, (source, "R_RISCV_RELAX"), (source + 4, "R_RISCV_RELAX")))
        address = symbols[targets[hi]]
        require(text[address:address + len(data)] == data and symbols[targets[lo]] == start + source,
                f"{obj}: wrong constant relocation")
        upper, lower = struct.unpack_from("<II", linked, offset)
        placeholder = struct.pack("<II", upper & 0xFFF, lower & 0xFFFFF)
        require(raw[source:source + 8] == placeholder, f"{obj}: wrong literal placeholder")
        patched[offset:offset + 8] = placeholder
    local_kinds = {"R_RISCV_BRANCH", "R_RISCV_RVC_BRANCH", "R_RISCV_RVC_JUMP"}
    for source, kind, name in relocs:
        if kind not in local_kinds:
            continue
        offset = source - 4 * sum(site < source for site in source_calls)
        if kind == "R_RISCV_RVC_BRANCH":
            target, width, mask = compressed_branch_target(linked, offset)
        else:
            target, width, mask = rv_local_target(linked, offset, kind)
        source_target = target + 4 * sum(site < target for site in sites)
        require(0 <= target < len(linked) and symbols.get(name) == start + source_target,
                f"{obj}: wrong loop or final status target")
        original = int.from_bytes(linked[offset:offset + width], "little")
        placeholder = (original & ~mask).to_bytes(width, "little")
        require(raw[source:source + width] == placeholder, f"{obj}: wrong local branch placeholder")
        expected.add((source, kind))
        patched[offset:offset + width] = placeholder
    require(set(targets) == expected and all(name == "*ABS*" for _, kind, name in relocs if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected RISC-V relocations")
    for site in reversed(sites):
        patched[site:site + 4] = power.RV_ABSOLUTE_CALL
    require(patched == raw, f"{obj}: bytes differ outside approved RISC-V relocations")


def verify_object(obj, os_name, isa, model, nm, objdump):
    code, outgoing, _, literals = model
    size = SIZES[isa] + (4 * len(CALLS) if isa == "riscv64" else 0)
    start = find_local(obj, LEAF, nm, size if os_name == "linux" else None)
    section = "__text" if os_name == "macos" else ".text"
    data = bytes(BINDER.object_text(objdump, obj, section))
    raw = data[start:start + size]
    relocs = relocs_at(obj, start, size, section, objdump)
    if isa == "riscv64":
        verify_riscv_object(obj, start, raw, data, model, power.local_symbols(obj, nm), relocs)
        return
    patched = bytearray(b"".join(code))
    expected = []
    kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
            ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
            ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
    for offset, child in zip(outgoing, CALLS, strict=True):
        if kind:
            expected.append((offset + (isa == "x86_64"), kind, child.LEAF))
            patched[offset:offset + (5 if isa == "x86_64" else 4)] = (
                b"\xe8\x00\x00\x00\x00" if isa == "x86_64" else b"\x00\x00\x00\x94")
        else:
            child_address = find_local(obj, child.LEAF, nm)
            require(calls([raw[offset:offset + (5 if isa == "x86_64" else 4)]], start + offset, isa)
                    == [(0, child_address)], f"{obj}: wrong child address")
    if os_name == "macos" and isa == "x86_64":
        symbol = "_" + multiply.binder.EXPORTED
        origin = power.local_symbols(obj, nm)[symbol]
        for (site, _), (constant, _) in zip(literals, CONSTANTS, strict=True):
            offset = data.find(constant)
            require(offset >= 0 and offset == data.rfind(constant), f"{obj}: expected a unique public constant")
            expected.append((site + 3, "X86_64_RELOC_SIGNED", symbol))
            struct.pack_into("<i", patched, site + 3, offset - origin)
    else:
        for (_, address), (expected_bytes, _) in zip(literal_positions(chunks(obj, start, raw, isa, objdump), start, isa),
                                                    CONSTANTS, strict=True):
            require(data[address:address + len(expected_bytes)] == expected_bytes, f"{obj}: object constant differs")
    require(sorted(relocs) == sorted(expected) and patched == raw, f"{obj}: object provenance differs")


def image_source(models):
    lines = ["namespace Crypto.BlsFp2Sqrt", ""]
    for raw, name in CONSTANTS:
        lines.append(f"def {name.lower()}Bytes : Array UInt8 := #[{', '.join(f'0x{b:02x}' for b in raw)}]")
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-sha", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas, constants = models[isa]
        lines += ["", f"def {prefix}CallOffsets : List Nat := {sites}"]
        for (_, name, _), delta in zip(CHILDREN, deltas, strict=True):
            lines.append(f"def {prefix}{name}Delta : Int := {delta}")
        for (site, delta), (_, name) in zip(constants, CONSTANTS, strict=True):
            lines += [f"def {prefix}{name}Site : Nat := {site}", f"def {prefix}{name}Delta : Int := {delta}"]
        lines += [f"def {prefix}Instructions : List (Array UInt8) := [",
                  ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]" for row in code), "]"]
    return "\n".join(lines + ["", "end Crypto.BlsFp2Sqrt", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    # The standard inverse checker configures its own multiplication binder.
    # Isolate that state and restore the archive member list after checking addition.
    require(nm == "llvm-nm", "the standard exponentiation verifier uses llvm-nm")
    verifier = Path(__file__).with_name("check_bls_fp_inverse_standard_linked_images.py")
    inversions = json.loads(subprocess.check_output(
        [sys.executable, "-I", verifier, "--build", build], cwd=root))
    members = addition.artifacts.CORE_OBJECTS
    try:
        additions = addition.check_all_profiles(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    finally:
        addition.artifacts.CORE_OBJECTS = members
    child_reports = {
        inverse: inversions,
        power: {target: data["fp_pow"] for target, data in inversions.items()},
        multiply: multiply.check(build, nm, root),
        addition: additions,
    }
    reports, models = {}, {}
    with TemporaryDirectory(prefix="bls-fp2-sqrt-linked-") as scratch:
        for target in inversions:
            folder_name = target.removesuffix("-sha")
            os_name, isa = folder_name.split("-", 1)
            suffix = target[len(folder_name):]
            adx = isa == "x86_64" and bool(suffix)
            member_name = "bls12381x.o" if adx else multiply.binder.MEMBER
            folder = build / folder_name
            obj, archive = folder / member_name, folder / f"libasm-crypto{suffix}.a"
            member, archived = obj.read_bytes(), archive.read_bytes()
            export = ("_" if os_name == "macos" else "") + multiply.binder.EXPORTED
            extracted = (multiply.binder.accelerated_object(archived, member_name, isa) if suffix else
                         BINDER.archive_object(archived, member_name))
            require(extracted == member, f"{target}: wrong archive member")
            index = BINDER.archive_binding(os_name, archived, member, export.encode(), member_name)
            probe = Path(scratch) / target
            relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
            children = {child: receipt[target] for child, receipt in child_reports.items()}
            model = inspect(probe, os_name, isa, children, nm, objdump, adx)
            require(models.setdefault("x86_64-sha" if adx else isa, model) == model, f"{target}: exact image differs across OS")
            verify_object(obj, os_name, isa, model, nm, objdump)
            code, sites, deltas, constants = model
            record = {
                "archive_member_entry": index, "archive_sha256": BINDER.sha256(archived),
                "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                "callee_deltas": deltas, "constants": constants, "callers": CALLER_SETUP[isa],
                **({"compressed_return_fetch_suffix_hex": "0100"} if isa == "riscv64" else {}),
                **{child.LEAF: receipt for child, receipt in children.items()},
            }
            if os_name != "macos":
                runner = folder / ("runner" + suffix + (".exe" if os_name == "windows" else ""))
                require(inspect(runner, os_name, isa, children, nm, objdump, adx) == model, f"{target}: runner differs")
                record["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            reports[target] = record
    source = image_source(models)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / IMAGE).read_text() == source, "Fp2-sqrt checked model differs")
    return json.loads(json.dumps(reports))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
