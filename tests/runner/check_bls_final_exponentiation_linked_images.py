"""Bind final exponentiation, its three exponents and all twenty child calls."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp12_cyclotomic_pow_linked_images as power
import check_bls_fp12_conjugate_linked_images as conjugate
import check_bls_fp12_frobenius_linked_images as frobenius
import check_bls_fp12_inverse_linked_images as inverse
import importlib.util
from concurrent.futures import ThreadPoolExecutor
from check_bls_fp_sub_linked_images import EXPORTED, MEMBER
from check_bls_fp_inverse_linked_images import relink
from check_bls_fp12_frobenius_linked_images import call_targets
import check_bls_fp12_mul_standard_linked_images as multiply
import check_bls_fp6_neg_linked_images as linked
import check_bls_fp_sub_linked_images as scalar
from check_arm64_artifacts import require

BINDER = linked.BINDER
LEAF = "crypto_bls_final_exponentiation"
MODEL = "lean/Models/BlsFinalExponentiationImage.lean"
SIZES = {'arm64': 376, 'riscv64': 340, 'x86_64': 478}
PARENT = "crypto_bls_pairing_check"
PARENT_SIZE = {'arm64': 1084, 'riscv64': 438, 'x86_64': 1572}
SETUPS = {'arm64': [(536, '096981d2894202f9800200918102129182020991')],
 'riscv64': [(318, '8562938282b4233059484a859305094813060924')],
 'x86_64': [(938, '48c78580040000480b0000488d7d00488db580040000488d9540020000')]}
CALLEES = (inverse, conjugate, multiply, frobenius, power)
ORDER = (inverse, conjugate, multiply, frobenius, frobenius, multiply, power, power,
         power, conjugate, frobenius, multiply, power, power, frobenius, frobenius,
         multiply, conjugate, multiply, multiply)
X = 0xd201000000010000
EXPONENTS = struct.pack("<QQQ", X, X + 1, (X + 1) // 3)


def table_address(code, entry, isa):
    raw = b"".join(code)
    if isa == "arm64":
        site = 0x3c
        adr, = struct.unpack_from("<I", raw, site)
        require(adr & 0x9F00001F == 0x10000016, "unexpected ARM exponent lookup")
        offset = scalar.signed(((adr >> 5) & 0x7FFFF) * 4 + ((adr >> 29) & 3), 21)
        return site, entry + site + offset
    if isa == "x86_64":
        site = 0x2d
        require(raw[site:site + 3] == bytes.fromhex("4c8d2d"), "unexpected x86 exponent lookup")
        relative, = struct.unpack_from("<i", raw, site + 3)
        return site, entry + site + 7 + relative
    site = 0x36
    upper, lower = struct.unpack_from("<II", raw, site)
    require(upper & 0xFFF == 0xA17 and lower & 0xFFFFF == 0xA0A13, "unexpected RV64 exponent lookup")
    relative = scalar.signed(upper >> 12, 20) * 4096 + scalar.signed(lower >> 20, 12)
    return site, entry + site + relative


def table_bytes(path, os_name, isa, address):
    if os_name == "linux":
        return scalar.elf_executable_bytes(path, address, len(EXPONENTS))
    reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
    return reader(path, isa, address, len(EXPONENTS), leaf=f"{LEAF} exponent table")


def inspect(path, os_name, isa, parents, nm, objdump):
    entry, raw = linked.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = scalar.chunks(path, entry, raw, isa, objdump)
    table_at, table = table_address(code, entry, isa)
    require(table_bytes(path, os_name, isa, table) == EXPONENTS, f"{path}: incorrect exponent table")
    targets = []
    for callee in CALLEES:
        address, data = linked.region(os_name, path, isa, callee.LEAF, callee.SIZES[isa], nm)
        require(BINDER.sha256(data) == parents[callee]["code_sha256"], f"{path}: linked {callee.LEAF} differs")
        targets.append(address)
    branches = call_targets(code, entry, isa)
    require([address for _, address in branches] == [targets[CALLEES.index(c)] for c in ORDER],
            f"{path}: wrong final exponentiation call sequence")
    if isa == "riscv64":
        for start, length in zip([entry, *targets], [SIZES[isa], *(callee.SIZES[isa] for callee in CALLEES)]):
            scalar.elf_executable_bytes(path, start + length, 2)
        require(scalar.elf_executable_bytes(path, entry + SIZES[isa], 2) == bytes(2),
                f"{path}: final exponentiation return fetch suffix differs")
    parent, body = linked.region(os_name, path, isa, PARENT, PARENT_SIZE[isa], nm)
    parent_code = scalar.chunks(path, parent, body, isa, objdump)
    sites = [i for i, target in call_targets(parent_code, parent, isa) if target == entry]
    require(sites == [i for i, _ in SETUPS[isa]], f"{path}: wrong final exponentiation calls")
    for site, args in SETUPS[isa]:
        require(body[site - len(args) // 2:site].hex() == args,
                f"{path}: wrong final exponentiation arguments at {site:#x}")
    return code, tuple(site for site, _ in branches), tuple(address - entry for address in targets), table_at, table - entry


def riscv_relocations(obj, nm, text, code, sites, table_at, entry, entries):
    symbols = {}
    for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines():
        fields = line.split()
        if len(fields) == 3:
            try:
                symbols[fields[2]] = int(fields[0], 16)
            except ValueError:
                pass

    def target_relocation(offset, style, target):
        options = [(off, kind, name) for off, kind, name in entries if off == offset and kind == style]
        require(len(options) == 1 and symbols.get(options[0][2]) == target,
                f"{obj}: wrong {style} relocation target at {offset:#x}: {options!r}, expected {target:#x}, got {[symbols.get(name) for _, _, name in options]}")
        return options[0]

    relocations = [
        target_relocation(0x26, "R_RISCV_BRANCH", entry + 0x2e),
        target_relocation(0x2c, "R_RISCV_RVC_JUMP", entry + 0x136 + 4 * len(sites)),
    ]
    high = [name for off, kind, name in entries if off == table_at and kind == "R_RISCV_PCREL_HI20"]
    require(len(high) == 1 and high[0] in symbols, f"{obj}: missing exponent table relocation")
    table = symbols[high[0]]
    require(text[table:table + len(EXPONENTS)] == EXPONENTS, f"{obj}: incorrect relocated exponent table")
    relocations.extend((
        target_relocation(table_at, "R_RISCV_PCREL_HI20", table),
        target_relocation(table_at + 4, "R_RISCV_PCREL_LO12_I", entry + table_at),
        (table_at, "R_RISCV_RELAX", "*ABS*"),
        (table_at + 4, "R_RISCV_RELAX", "*ABS*"),
    ))
    code = bytearray(b"".join(code))
    require(code[0x26:0x2a] == bytes.fromhex("63f46200") and code[0x2c:0x2e] == bytes.fromhex("29a2"),
            f"{obj}: unexpected scratch capacity branches")
    code[0x26:0x2a] = bytes.fromhex("63f06200")
    code[0x2c:0x2e] = bytes.fromhex("01a0")
    for offset, mask in ((table_at, 0xFFF), (table_at + 4, 0xFFFFF)):
        word, = struct.unpack_from("<I", code, offset)
        struct.pack_into("<I", code, offset, word & mask)
    return bytes(code), relocations


def object_provenance(obj, os_name, isa, model, nm, objdump):
    code, sites, _, table_at, _ = model
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    width = SIZES[isa] + (4 * len(ORDER) if isa == "riscv64" else 0)
    text = bytes(BINDER.object_text(objdump, obj, section))
    actual = text[entry:entry + width]
    expected = b"".join(code)
    entries = scalar.relocs_at(obj, entry, width, section, objdump)
    required = []
    if isa != "riscv64" and not (isa == "x86_64" and os_name == "macos"):
        _, table = table_address([actual], entry, isa)
        require(text[table:table + len(EXPONENTS)] == EXPONENTS, f"{obj}: incorrect object exponent table")
    if isa == "riscv64":
        expected, required = riscv_relocations(obj, nm, text, code, sites, table_at, entry, entries)
    for i, (site, callee) in reversed(tuple(enumerate(zip(sites, ORDER, strict=True)))):
        if isa == "riscv64":
            unrelaxed = site + 4 * i
            required.extend(((unrelaxed, "R_RISCV_CALL_PLT", callee.LEAF), (unrelaxed, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:site] + bytes.fromhex("97000000e7800000") + expected[site + 4:]
        elif isa == "arm64" and os_name == "windows":
            required.append((site, "IMAGE_REL_ARM64_BRANCH26", callee.LEAF))
            expected = expected[:site] + bytes.fromhex("00000094") + expected[site + 4:]
        elif isa == "x86_64" and os_name != "linux":
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            required.append((site + 1, kind, callee.LEAF))
            expected = expected[:site + 1] + bytes(4) + expected[site + 5:]
    if isa == "x86_64" and os_name == "macos":
        required.append((table_at + 3, "X86_64_RELOC_SIGNED", "_crypto_kzg_recover_cells_and_kzg_proofs"))
        expected = expected[:table_at + 3] + bytes(4) + expected[table_at + 7:]
        actual = actual[:table_at + 3] + bytes(4) + actual[table_at + 7:]
    require(sorted(entries) == sorted(required), f"{obj}: unexpected relocations {entries!r}")
    require(actual == expected, f"{obj}: bytes differ outside checked relocations")


def image_source(models):
    out = ["namespace Crypto.BlsFinalExponentiation"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv"), ("x86_64-sha", "x86ADX")):
        code, sites, calls, table_at, table_delta = models[isa]
        out.extend(("", f"def {name}CallSites : List Nat := {list(sites)}"))
        for child, delta in zip(("Inverse", "Conjugate", "Multiply", "Frobenius", "Power"), calls, strict=True):
            out.append(f"def {name}{child}Delta : Int := {delta}")
        out.extend((f"def {name}ExponentOffset : Nat := {table_at}",
                    f"def {name}ExponentDelta : Int := {table_delta}",
                    f"def {name}Instructions : List (Array UInt8) := ["))
        for i, chunk in enumerate(code):
            suffix = "," if i + 1 < len(code) else ""
            out.append("  #[" + ", ".join(f"0x{byte:02x}" for byte in chunk) + "]" + suffix)
        out.append("]")
    limbs = ", ".join(f"0x{word:016x}" for word in struct.unpack("<3Q", EXPONENTS))
    out.extend(("", f"def exponentWords : List (BitVec 64) := [{limbs}]", "", "end Crypto.BlsFinalExponentiation", ""))
    return "\n".join(out)


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    reports = {child: child.check(build, nm, root, objdump=objdump, lld=lld,
                                 lld_link=lld_link, ld64=ld64) for child in CALLEES}

    accelerated = conjugate.check(build, nm, root, objdump=objdump, lld=lld,
                                  lld_link=lld_link, ld64=ld64, accelerated=True)
    reports[conjugate].update({k + "-sha": v for k, v in accelerated.items()})
    require(len(reports[multiply]) == 13 and all(set(r) == set(reports[multiply]) for r in reports.values()),
            "Fp12 final exponentiation requires the same thirteen profiles for every child")

    def inspect_isa(isa):
        # Use an independent member inventory per ISA. SHA profiles replace
        # sha256.o, and the x86 ADX profile also replaces bls12381.o.
        spec = importlib.util.spec_from_file_location("archive_inventory",
                                                      Path(__file__).with_name("check_arm64_artifacts.py"))
        inventory = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(inventory)
        baseline = inventory.CORE_OBJECTS
        results, wrappers = {}, {}
        with TemporaryDirectory(prefix="bls-final-exponentiation-") as scratch:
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
                code, sites, deltas, table_at, table_delta = wrapper
                object_provenance(obj, os_name, isa, wrapper, nm, objdump)
                result = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(raw_archive),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites, "callee_deltas": deltas,
                    "table_offset": table_at, "table_delta": table_delta,
                    "table_sha256": BINDER.sha256(EXPONENTS),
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
    require(len(results) == 13 and len(wrappers) == 4, "missing Fp12 final exponentiation profiles")
    require(wrappers["x86_64-sha"][1] == wrappers["x86_64"][1], "ADX call offsets differ")
    source = image_source(wrappers)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / MODEL).read_text() == source, "Fp12 final exponentiation model differs from checked targets")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
