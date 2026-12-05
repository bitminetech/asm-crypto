"""Bind Fp12 Frobenius, its fixed tables, and its scalar and quadratic callees."""

import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_mul_linked_images as multiply
import check_bls_fp_neg_linked_images as negate
import check_bls_fp6_neg_linked_images as linked
from check_arm64_artifacts import require

BINDER = linked.BINDER
LEAF = "crypto_bls_fp12_frobenius"
MODEL = "lean/Models/BlsFp12FrobeniusImage.lean"
TABLE_MODEL = "lean/Models/BlsFp12FrobeniusTable.lean"
SIZES = {"arm64": 172, "x86_64": 208, "riscv64": 160}
CALLEES = (negate, multiply)
DEGREES = (0, 2, 4, 1, 3, 5)
INDEX_BYTES = b"".join(struct.pack("<HH", 96 * i, degree) for i, degree in enumerate(DEGREES))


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
    spans = (negate.LAYOUT[isa][1], multiply.SIZES[isa])
    targets = []
    for callee, model, size in zip(CALLEES, parents, spans):
        address, data = linked.region(os_name, path, isa, callee.LEAF, size, nm)
        require(data == b"".join(model[isa][0]), f"{path}: linked {callee.LEAF} mismatch")
        targets.append(address)
    branches = call_targets(code, base, isa)
    require([target for _, target in branches] == targets, f"{path}: unexpected Frobenius callees")
    if isa == "riscv64":
        for start, length in zip([base, *targets], [SIZES[isa], *spans]):
            negate.elf_executable_bytes(path, start + length, 2)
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
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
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


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    parent_reports = [callee.verify(build, nm, objdump, lld, lld_link, ld64) for callee in CALLEES]
    parents = [item[1] for item in parent_reports]
    reports = {}
    models = {}
    with TemporaryDirectory() as scratch:
        for isa in SIZES:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                directory = build / target
                obj, archive = directory / negate.MEMBER, directory / "libasm-crypto.a"
                contents, archive_bytes = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + negate.EXPORTED
                require(BINDER.archive_object(archive_bytes, negate.MEMBER) == contents, f"{target}: archive mismatch")
                index = BINDER.archive_binding(os_name, archive_bytes, contents, export.encode(), negate.MEMBER)
                probe = Path(scratch) / target
                linked.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, parents, nm, objdump)
                require(models.setdefault(isa, model) == model, f"{target}: linked Frobenius image mismatch")
                object_provenance(obj, os_name, isa, model, nm, objdump)
                runner_hash = {}
                if os_name != "macos":
                    runner = directory / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(runner, os_name, isa, parents, nm, objdump) == model,
                            f"{target}: runner Frobenius image mismatch")
                    runner_hash = {"runner_sha256": BINDER.sha256(runner.read_bytes())}
                reports[target] = {
                    "archive_member_entry": index, "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(contents), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(model[0])), "call_offsets": model[1],
                    "callee_deltas": model[2], "table_references": model[3], "table_sha256": BINDER.sha256(model[4]),
                    "callees": {callee.LEAF: report[0][target] for callee, report in zip(CALLEES, parent_reports)},
                    **runner_hash,
                }
    constants = models["arm64"][4]
    require(all(model[4] == constants for model in models.values()), "Frobenius powers differ by ISA")
    if generate:
        generate.write_text(image_source(models))
    else:
        require((root / MODEL).read_text() == image_source(models), "Native Frobenius byte model differs")
        require((root / TABLE_MODEL).read_text() == table_source(constants), "Native Frobenius tables differ")
        for callee in CALLEES:
            callee.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
