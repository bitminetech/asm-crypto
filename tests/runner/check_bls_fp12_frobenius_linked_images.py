"""Bind Fp12 Frobenius, its fixed tables, and its scalar and quadratic callees."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_mul_standard_linked_images as multiply
import check_bls_fp_neg_standard_linked_images as negative
from check_bls_fp_sub_linked_images import EXPORTED, MEMBER
from check_bls_fp_inverse_linked_images import relink
import check_bls_fp_neg_linked_images as negate
import check_bls_fp6_neg_linked_images as linked
from check_arm64_artifacts import require

BINDER = linked.BINDER
LEAF = "crypto_bls_fp12_frobenius"
MODEL = "lean/Models/BlsFp12FrobeniusImage.lean"
TABLE_MODEL = "lean/Models/BlsFp12FrobeniusTable.lean"
SIZES = {"arm64": 172, "x86_64": 208, "riscv64": 160}
CALLEES = (negative, multiply)
DEGREES = (0, 2, 4, 1, 3, 5)
INDEX_BYTES = b"".join(struct.pack("<HH", 96 * i, degree) for i, degree in enumerate(DEGREES))


# The final exponentiation passes T→A, A→C, A→T, B→U, then U→T.
PARENT = "crypto_bls_final_exponentiation"
PARENT_SIZE = {"arm64": 0x164, "x86_64": 0x1ec, "riscv64": 0x1b2}
SETUPS = {
    "arm64": (
        (0x5c, "a0020091a1021291"),
        (0x68, "a0021291a1022491"),
        (0xc0, "a0021291a1020091"),
        (0xfc, "a0021b91a1022d91"),
        (0x108, "a0022d91a1020091"),
    ),
    "x86_64": (
        (0x65, "498d3c24498db42480040000"),
        (0x7a, "498dbc2480040000498db42400090000"),
        (0x104, "498dbc2480040000498d3424"),
        (0x164, "498dbc24c0060000498db424400b0000"),
        (0x175, "498dbc24400b0000498d3424"),
    ),
    "riscv64": (
        (0x5e, "4e8593850948"),
        (0x6e, "13850948a54fa20fb385f901"),
        (0xe0, "13850948ce85"),
        (0x130, "1385096c856f938f0fb4b385f901"),
        (0x140, "856f938f0fb43385f901ce85"),
    ),
}


def adr(word, pc):
    immediate = ((word >> 5) & 0x7ffff) * 4 + ((word >> 29) & 3)
    return pc + negate.signed(immediate, 21)


def table_references(code, base, isa):
    addresses = []
    pc = base
    for i, instruction in enumerate(code):
        if isa == "arm64":
            word = int.from_bytes(instruction, "little")
            if word & 0x9f000000 == 0x10000000:
                addresses.append((word & 31, pc - base, adr(word, pc)))
        elif isa == "x86_64":
            if len(instruction) == 7 and instruction[:3] in (b"\x4c\x8d\x25", b"\x48\x8d\x05"):
                addresses.append((instruction[2], pc - base, pc + 7 + int.from_bytes(instruction[3:], "little", signed=True)))
        elif len(instruction) == 4:
            word = int.from_bytes(instruction, "little")
            if word & 127 == 23:
                register = (word >> 7) & 31
                add = int.from_bytes(code[i + 1], "little")
                require(len(code[i + 1]) == 4 and add & 0xfffff == 19 | register << 7 | register << 15,
                        f"Unexpected Frobenius AUIPC/ADDI pair at {pc:#x}")
                offset = negate.signed(word >> 12, 20) * 4096 + negate.signed(add >> 20, 12)
                addresses.append((register, pc - base, pc + offset))
        pc += len(instruction)
    registers = {"arm64": [21, 9], "x86_64": [0x25, 5], "riscv64": [19, 5]}
    require([reg for reg, _, _ in addresses] == registers[isa], f"{isa}: unexpected Frobenius table references")
    return [(offset, address - base) for _, offset, address in addresses]


def call_targets(code, base, isa):
    if isa != "arm64":
        return linked.calls(code, base, isa)
    result = []
    for i, instruction in enumerate(code):
        word = int.from_bytes(instruction, "little")
        if word >> 26 == 37:
            result.append((4 * i, base + 4 * i + 4 * negate.signed(word & 0x3ffffff, 26)))
    return result


def table_reader(path, os_name, isa, address, width):
    if os_name == "linux":
        return negate.elf_executable_bytes(path, address, width)
    reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
    return reader(path, isa, address, width, leaf="Fp12 Frobenius table")


def inspect(path, os_name, isa, parents, nm, objdump):
    base, raw = linked.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = negate.chunks(path, base, raw, isa, objdump)
    references = table_references(code, base, isa)
    constants = table_reader(path, os_name, isa, base + references[0][1], 576)
    indices = table_reader(path, os_name, isa, base + references[1][1], 24)
    require(indices == INDEX_BYTES, f"{path}: unexpected Frobenius coefficient permutation")
    spans = (negative.LAYOUT[isa][1], multiply.SIZES[isa])
    targets = []
    for callee, size in zip(CALLEES, spans, strict=True):
        address, data = linked.region(os_name, path, isa, callee.LEAF, size, nm)
        require(BINDER.sha256(data) == parents[callee]["code_sha256"], f"{path}: linked {callee.LEAF} mismatch")
        targets.append(address)
    branches = call_targets(code, base, isa)
    require([target for _, target in branches] == targets, f"{path}: unexpected Frobenius callees")
    if isa == "riscv64":
        require(negate.elf_executable_bytes(path, base + SIZES[isa], 2) == bytes.fromhex("1301"),
                f"{path}: Frobenius return fetch suffix differs")
        for start, length in zip(targets, spans, strict=True):
            negate.elf_executable_bytes(path, start + length, 2)
    parent, body = linked.region(os_name, path, isa, PARENT, PARENT_SIZE[isa], nm)
    parent_code = negate.chunks(path, parent, body, isa, objdump)
    sites = [i for i, target in call_targets(parent_code, parent, isa) if target == base]
    require(sites == [i for i, _ in SETUPS[isa]], f"{path}: wrong Frobenius calls")
    for site, args in SETUPS[isa]:
        require(body[site - len(args) // 2:site].hex() == args,
                f"{path}: wrong Frobenius arguments at {site:#x}")
    return code, tuple(offset for offset, _ in branches), tuple(target - base for target in targets), references, constants


def object_provenance(obj, os_name, isa, model, nm, objdump):
    code, calls, _, references, constants = model
    section = "__text" if os_name == "macos" else ".text"
    base, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    text = bytes(BINDER.object_text(objdump, obj, section))
    width = SIZES[isa] + (8 if isa == "riscv64" else 0)
    actual = text[base:base + width]
    expected = b"".join(code)
    require(text.count(constants) == 1 and text.count(INDEX_BYTES) == 1,
            f"{obj}: expected unique exact Frobenius tables")
    entries = negate.relocs_at(obj, base, width, section, objdump)
    required = []
    for i, (call, callee) in reversed(tuple(enumerate(zip(calls, CALLEES)))):
        if isa == "riscv64":
            offset = call + 4 * i
            required.extend(((offset, "R_RISCV_CALL_PLT", callee.LEAF), (offset, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:call] + bytes.fromhex("97000000e7800000") + expected[call + 4:]
        elif isa == "arm64" and os_name == "windows":
            required.append((call, "IMAGE_REL_ARM64_BRANCH26", callee.LEAF))
            expected = expected[:call] + bytes.fromhex("00000094") + expected[call + 4:]
        elif isa == "x86_64" and os_name != "linux":
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            required.append((call + 1, kind, callee.LEAF))
            expected = expected[:call + 1] + bytes(4) + expected[call + 5:]
    if isa == "riscv64":
        symbols = {row.split()[-1]: int(row.split()[0], 16)
                   for row in subprocess.check_output([nm, "-an", obj], text=True).splitlines()
                   if re.match(r"^[0-9a-f]+ [a-zA-Z] ", row)}
        def check_target(offset, kind, address):
            names = [sym for off, style, sym in entries if off == offset and style == kind]
            require(len(names) == 1 and symbols.get(names[0]) == address,
                    f"{obj}: unexpected {kind} target at {offset:#x}")
            required.append((offset, kind, names[0]))
        expected = bytearray(expected)
        for (offset, _), table in zip(references, (constants, INDEX_BYTES)):
            check_target(offset, "R_RISCV_PCREL_HI20", text.find(table))
            check_target(offset + 4, "R_RISCV_PCREL_LO12_I", base + offset)
            required.extend(((offset, "R_RISCV_RELAX", "*ABS*"), (offset + 4, "R_RISCV_RELAX", "*ABS*")))
            for off, mask in ((offset, 0xfff), (offset + 4, 0xfffff)):
                instruction, = struct.unpack_from("<I", expected, off)
                struct.pack_into("<I", expected, off, instruction & mask)
        branch = calls[-1] + 8 + 8
        require(int.from_bytes(expected[branch:branch + 4], "little") & 0x7f == 0x63,
                f"{obj}: expected the outer loop branch")
        check_target(branch, "R_RISCV_BRANCH", base + references[1][0])
        instruction, = struct.unpack_from("<I", expected, branch)
        struct.pack_into("<I", expected, branch, instruction & 0x01fff07f)
    if isa == "x86_64" and os_name == "macos":
        expected = bytearray(expected)
        actual = bytearray(actual)
        for offset, _ in references:
            required.append((offset + 3, "X86_64_RELOC_SIGNED", "_crypto_kzg_recover_cells_and_kzg_proofs"))
            expected[offset + 3:offset + 7] = bytes(4)
            actual[offset + 3:offset + 7] = bytes(4)
    require(sorted(entries) == sorted(required), f"{obj}: unexpected relocations {entries!r}")
    require(actual == expected, f"{obj}: Frobenius bytes differ outside verified relocations")


def image_source(models):
    output = ["namespace Crypto.BlsFp12Frobenius"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-sha", "x86Sha"), ("riscv64", "riscv")):
        code, calls, targets, references, _ = models[isa]
        output.extend(("", f"def {prefix}NegateOffset : Nat := {calls[0]}",
                       f"def {prefix}MultiplyOffset : Nat := {calls[1]}",
                       f"def {prefix}NegateDelta : Int := {targets[0]}",
                       f"def {prefix}MultiplyDelta : Int := {targets[1]}",
                       f"def {prefix}PowersDelta : Int := {references[0][1]}",
                       f"def {prefix}PositionsDelta : Int := {references[1][1]}",
                       f"def {prefix}Instructions : List (Array UInt8) := ["))
        output.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in item) + "]," for item in code[:-1])
        output.extend(("  #[" + ", ".join(f"0x{byte:02x}" for byte in code[-1]) + "]", "]"))
    return "\n".join(output + ["", "end Crypto.BlsFp12Frobenius", ""])


def table_source(constants):
    words = struct.unpack("<72Q", constants)
    result = ["import Reference.BlsFp12Frobenius", "import Proofs.BlsFp6Neg.Limbs", "",
              "namespace Crypto.BlsFp12Frobenius", "", "open Crypto.BlsFp2Add (Coefficients)", "",
              "def table : Fin 6 → Coefficients"]
    for i in range(6):
        low = ", ".join(f"0x{word:016x}" for word in words[12*i:12*i+6])
        high = ", ".join(f"0x{word:016x}" for word in words[12*i+6:12*i+12])
        result.extend((f"  | {i} => ⟨⟨{low}⟩,", f"          ⟨{high}⟩⟩"))
    result.extend(("", "def degree : Fin 6 → Fin 6"))
    result.extend(f"  | {i} => {k}" for i, k in enumerate(DEGREES))
    return "\n".join(result + ["", "end Crypto.BlsFp12Frobenius", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    reports = {child: child.check(build, nm, root, objdump=objdump, lld=lld,
                                 lld_link=lld_link, ld64=ld64) for child in CALLEES}

    accelerated = negative.check(build, nm, root, objdump=objdump, lld=lld,
                                 lld_link=lld_link, ld64=ld64, accelerated=True)
    reports[negative].update({target + "-sha": entry for target, entry in accelerated.items()})
    require(len(reports[multiply]) == 13 and all(set(r) == set(reports[multiply]) for r in reports.values()),
            "Fp12 Frobenius requires the same thirteen profiles for every child")

    def inspect_isa(isa):
        # Use an independent member inventory per ISA. SHA profiles replace
        # sha256.o, and the x86 ADX profile also replaces bls12381.o.
        spec = importlib.util.spec_from_file_location("archive_inventory",
                                                      Path(__file__).with_name("check_arm64_artifacts.py"))
        inventory = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(inventory)
        baseline = inventory.CORE_OBJECTS
        results, wrappers = {}, {}
        with TemporaryDirectory(prefix="bls-fp12-frobenius-") as scratch:
            for target in reports[multiply]:
                normal = target.removesuffix("-sha")
                os_name, arch = normal.split("-", 1)
                if arch != isa:
                    continue
                suffix = target[len(normal):]
                adx = bool(suffix) and isa == "x86_64"
                key = "x86_64-sha" if adx else isa
                member_name = "bls12381x.o" if adx else MEMBER
                folder = build / normal
                obj, archive = folder / member_name, folder / f"libasm-crypto{suffix}.a"
                member, raw_archive = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + EXPORTED
                inventory.CORE_OBJECTS = tuple(
                    member_name if name == "bls12381.o" else
                    "sha256x.o" if suffix and name == "sha256.o" else name for name in baseline)
                require(inventory.archive_object(raw_archive, member_name) == member,
                        f"{target}: archive member differs from the object")
                index = BINDER.archive_binding(os_name, raw_archive, member, export.encode(), member_name)
                probe = Path(scratch) / target
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                children = {child: report[target] for child, report in reports.items()}
                wrapper = inspect(probe, os_name, isa, children, nm, objdump)
                require(wrappers.setdefault(key, wrapper) == wrapper, f"{target}: different linked wrapper")
                code, sites, deltas, references, constants = wrapper
                object_provenance(obj, os_name, isa, wrapper, nm, objdump)
                result = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(raw_archive),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites, "callee_deltas": deltas,
                    "table_offsets": references,
                    "powers_sha256": BINDER.sha256(constants),
                    "positions_sha256": BINDER.sha256(INDEX_BYTES),
                    "caller_setups": SETUPS[isa],
                    **{child.LEAF: report for child, report in children.items()},
                }
                if os_name != "macos":
                    runner = folder / ("runner" + suffix + (".exe" if os_name == "windows" else ""))
                    require(inspect(runner, os_name, isa, children, nm, objdump) == wrapper,
                            f"{target}: runner differs from relink")
                    result["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                results[target] = result
        return results, wrappers

    results, wrappers = {}, {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        for entries, models in pool.map(inspect_isa, SIZES):
            results.update(entries)
            wrappers.update(models)
    require(len(results) == 13 and len(wrappers) == 4, "missing Fp12 Frobenius profiles")
    for wrapper in wrappers.values():
        require((root / TABLE_MODEL).read_text() == table_source(wrapper[4]),
                "Frobenius coefficient table differs")
    source = image_source(wrappers)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / MODEL).read_text() == source, "Fp12 Frobenius model differs from checked targets")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
