#!/usr/bin/env python3
"""Bind the G2 Psi wrapper, its constants, callees, and enclosing call."""
import argparse
import json
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_bls_fp2_mul_linked_images as multiply
import check_bls_fp_neg_linked_images as negate
import check_bls_g2_affine_linked_images as affine
import check_bls_fp_mul_linked_images as fp_mul
import check_bls_fp_pow_linked_images as power
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at, signed
from check_kzg_fr_inverse_linked_images import find_local, rv_local_target

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_psi"
IMAGE = Path("lean/Models/BlsPsiImage.lean")
SIZES = {"arm64": 0x19C, "x86_64": 0x25E, "riscv64": 0x126}
CHILDREN = ((affine, "Affine", affine.SIZES),
            (multiply, "Mul", multiply.SIZES),
            (negate, "Neg", {isa: size for isa, (_, size) in negate.LAYOUT.items()}))
NAMES = {affine: affine.ENTRY, multiply: multiply.LEAF, negate: negate.LEAF}
CALLS = (affine, negate, multiply, negate, multiply)
REGISTERS = {"arm64": (21, 11), "x86_64": (12, 1), "riscv64": (19, 29)}


def encoded_multiplier(exponent):
    modulus = fp_mul.P

    def product(a, b):
        return ((a[0] * b[0] - a[1] * b[1]) % modulus,
                (a[0] * b[1] + a[1] * b[0]) % modulus)

    value, power = (1, 0), (1, 1)
    while exponent:
        if exponent & 1:
            value = product(value, power)
        power = product(power, power)
        exponent >>= 1
    a, b = value
    inverse_norm = pow((a * a + b * b) % modulus, -1, modulus)
    radix = 2**384 % modulus
    return b"".join((coefficient * radix * inverse_norm % modulus).to_bytes(48, "little")
                    for coefficient in (a, -b))


CONSTANTS = ((encoded_multiplier((fp_mul.P - 1) // 3) +
              encoded_multiplier((fp_mul.P - 1) // 2), "Multipliers"),
             ((2**384 % fp_mul.P).to_bytes(48, "little"), "One"))
CALLER = "crypto_bls_clear_cofactor"
CALLER_SIZES = {"arm64": 244, "x86_64": 310, "riscv64": 220}


def constant_addend(isa, index):
    # ARM and RV form the public base-field record pointer before adding the
    # displacement of its Montgomery-one field.
    return 56 if index == 1 and isa != "x86_64" else 0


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
        elif isa == "x86_64" and instruction[:3] in (b"\x4c\x8d\x25", b"\x48\x8d\x0d"):
            register = ((instruction[2] >> 3) & 7) + (8 if instruction[0] & 4 else 0)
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


def inspect(path, os_name, isa, checked, nm, objdump):
    address, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = chunks(path, address, raw, isa, objdump)
    addresses = {}
    for child, _, lengths in CHILDREN:
        entry, data = region(os_name, path, isa, NAMES[child], lengths[isa], nm)
        require(BINDER.sha256(data) == checked[child]["code_sha256"], f"{path}: {NAMES[child]} differs")
        addresses[child] = entry
    outgoing = calls(code, address, isa)
    require([target for _, target in outgoing] == [addresses[child] for child in CALLS],
            f"{path}: ordered Psi child calls differ")
    constants = literal_positions(code, address, isa)
    for i, ((_, at), (expected, name)) in enumerate(zip(constants, CONSTANTS, strict=True)):
        require(power.data_at(path, os_name, isa, at + constant_addend(isa, i), len(expected)) == expected,
                f"{path}: {name} differs")
    if isa == "riscv64":
        elf_executable_bytes(path, address + SIZES[isa], 2)
    parent, parent_raw = region(os_name, path, isa, CALLER, CALLER_SIZES[isa], nm)
    caller_code = chunks(path, parent, parent_raw, isa, objdump)
    incoming = [site for site, target in calls(caller_code, parent, isa) if target == address]
    require(len(incoming) == 1, f"{path}: clear-cofactor Psi call differs")
    return (code, [site for site, _ in outgoing], [addresses[child] - address for child, _, _ in CHILDREN],
            [(site, target - address) for site, target in constants],
            (parent - address, incoming[0], BINDER.sha256(parent_raw)))



def compressed_branch_target(code, offset):
    word = struct.unpack_from("<H", code, offset)[0]
    require(word & 0xC003 == 0xC001, "expected C.BEQZ or C.BNEZ")
    disp = ((word >> 12 & 1) << 8) | ((word >> 10 & 3) << 3) | ((word >> 5 & 3) << 6)
    disp |= ((word >> 3 & 3) << 1) | ((word >> 2 & 1) << 5)
    return offset + signed(disp, 9), 2, 0x1C7C


def verify_riscv_object(obj, start, raw, text, model, symbols, relocs):
    code, sites, _, literals, _ = model
    linked = b"".join(code)
    patched = bytearray(linked)
    source_calls = [site + 4 * i for i, site in enumerate(sites)]
    targets = {(offset, kind): name for offset, kind, name in relocs}
    require(len(targets) == len(relocs), f"{obj}: duplicate RV64 relocations")
    expected = set()
    for i, (site, child) in enumerate(zip(source_calls, CALLS, strict=True)):
        require(targets.get((site, "R_RISCV_CALL_PLT")) == NAMES[child], f"{obj}: incorrect child relocation")
        expected.update(((site, "R_RISCV_CALL_PLT"), (site, "R_RISCV_RELAX")))
        require(raw[site:site + 8] == power.RV_ABSOLUTE_CALL, f"{obj}: wrong call placeholder")
    for i, ((offset, _), (data, _)) in enumerate(zip(literals, CONSTANTS, strict=True)):
        source = offset + 4 * sum(site < offset for site in sites)
        hi = (source, "R_RISCV_PCREL_HI20")
        lo = (source + 4, "R_RISCV_PCREL_LO12_I")
        expected.update((hi, lo, (source, "R_RISCV_RELAX"), (source + 4, "R_RISCV_RELAX")))
        address = symbols[targets[hi]] + constant_addend("riscv64", i)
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
    code, outgoing, _, literals, _ = model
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
            expected.append((offset + (isa == "x86_64"), kind, NAMES[child]))
            patched[offset:offset + (5 if isa == "x86_64" else 4)] = (
                b"\xe8\x00\x00\x00\x00" if isa == "x86_64" else b"\x00\x00\x00\x94")
        else:
            child_address = find_local(obj, NAMES[child], nm)
            require(calls([raw[offset:offset + (5 if isa == "x86_64" else 4)]], start + offset, isa)
                    == [(0, child_address)], f"{obj}: wrong child address")
    if os_name == "macos" and isa == "x86_64":
        symbol = "_" + fp_mul.EXPORTED
        origin = power.local_symbols(obj, nm)[symbol]
        for (site, delta), (constant, _) in zip(literals, CONSTANTS, strict=True):
            addend = struct.unpack_from("<i", raw, site + 3)[0]
            address = origin + addend
            require(address - start == delta and 0 <= address <= len(data) - len(constant) and
                    data[address:address + len(constant)] == constant,
                    f"{obj}: Mach-O public constant relocation differs")
            expected.append((site + 3, "X86_64_RELOC_SIGNED", symbol))
            struct.pack_into("<i", patched, site + 3, addend)
    else:
        for i, ((_, address), (expected_bytes, _)) in enumerate(zip(
                literal_positions(chunks(obj, start, raw, isa, objdump), start, isa), CONSTANTS, strict=True)):
            address += constant_addend(isa, i)
            require(data[address:address + len(expected_bytes)] == expected_bytes, f"{obj}: object constant differs")
    require(sorted(relocs) == sorted(expected) and patched == raw, f"{obj}: object provenance differs")


def image_source(models):
    lines = ["namespace Crypto.BlsPsi", ""]
    for raw, name in CONSTANTS:
        lines.append(f"def {name.lower()}Bytes : Array UInt8 := #[{', '.join(f'0x{b:02x}' for b in raw)}]")
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, deltas, constants, (parent, incoming, _) = models[isa]
        lines += ["", f"def {prefix}CallOffsets : List Nat := {sites}",
                  f"def {prefix}ClearCofactorDelta : Int := {parent}",
                  f"def {prefix}ClearCofactorCall : Nat := {incoming}"]
        for (_, name, _), delta in zip(CHILDREN, deltas, strict=True):
            lines.append(f"def {prefix}{name}Delta : Int := {delta}")
        for (site, delta), (_, name) in zip(constants, CONSTANTS, strict=True):
            lines += [f"def {prefix}{name}Site : Nat := {site}", f"def {prefix}{name}Delta : Int := {delta}"]
        lines += [f"def {prefix}Instructions : List (Array UInt8) := [",
                  ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]" for row in code), "]"]
    return "\n".join(lines + ["", "end Crypto.BlsPsi", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    child_reports = {child: child.check(build, nm, root, objdump=objdump, lld=lld,
                                       lld_link=lld_link, ld64=ld64) for child, _, _ in CHILDREN}
    reports, models = {}, {}
    with TemporaryDirectory(prefix="bls-psi-linked-") as scratch:
        for isa in SIZES:
            for os_name in (("linux",) if isa == "riscv64" else ("linux", "macos", "windows")):
                target = f"{os_name}-{isa}"
                folder = build / target
                obj, archive = folder / fp_mul.MEMBER, folder / "libasm-crypto.a"
                member, archived = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + fp_mul.EXPORTED
                require(BINDER.archive_object(archived, fp_mul.MEMBER) == member, f"{target}: wrong archive member")
                index = BINDER.archive_binding(os_name, archived, member, export.encode(), fp_mul.MEMBER)
                probe = Path(scratch) / target
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                children = {child: receipt[target] for child, receipt in child_reports.items()}
                model = inspect(probe, os_name, isa, children, nm, objdump)
                previous = models.setdefault(isa, model)
                different = [index for index, (left, right) in enumerate(zip(previous, model, strict=True)) if left != right]
                require(not different, f"{target}: exact image differs across OS in fields {different}: "
                        f"baseline {previous[1:]}; candidate {model[1:]}")
                verify_object(obj, os_name, isa, model, nm, objdump)
                code, sites, deltas, constants, parent = model
                record = {
                    "archive_member_entry": index, "archive_sha256": BINDER.sha256(archived),
                    "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                    "callee_deltas": deltas, "constants": constants, "clear_cofactor": parent,
                    **{NAMES[child]: receipt for child, receipt in children.items()},
                }
                if os_name != "macos":
                    runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(runner, os_name, isa, children, nm, objdump) == model, f"{target}: runner differs")
                    record["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                reports[target] = record
    source = image_source(models)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / IMAGE).read_text() == source, "Psi checked model differs")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
