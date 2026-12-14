"""Bind the Fp12 product, its checked Fp6 callees and all three callers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp6_add_standard_linked_images as add
import check_bls_fp6_mul_standard_linked_images as mul
import check_bls_fp6_mul_v_standard_linked_images as rotate
import check_bls_fp6_sub_standard_linked_images as subtract
from check_arm64_artifacts import require
from check_bls_fp_sub_linked_images import EXPORTED, MEMBER, elf_executable_bytes, relocs_at
from check_bls_fp_inverse_linked_images import BINDER, ROOT, calls, chunks, region, relink

LEAF = "crypto_bls_fp12_mul"
MODEL = Path("lean/Models/BlsFp12MulStandardImage.lean")
SIZES = {"arm64": 0xdc, "x86_64": 0xfd, "riscv64": 0xd6}
CALLEES = ((mul, "Mul"), (rotate, "Rotate"), (subtract, "Sub"), (add, "Add"))
CALL_ORDER = tuple(child.LEAF for child in (mul, mul, add, add, mul, subtract, subtract, rotate, add))
# The eight native call sites use disjoint destinations. Bind the argument
# materialization as well as the direction of each branch.
PARENTS = (
    "crypto_bls_fp12_cyclotomic_pow",
    "crypto_bls_final_exponentiation",
    "crypto_bls_pairing_check",
)
INCOMING = {
    "arm64": (
        (0x17c, (
            (0x12c, "e00300918102009162020091"),
        )),
        (0x164, (
            (0x50, "a0021291a1022d91a2020091"),
            (0x78, "a0022491a1020091a2020991"),
            (0xd0, "a0020091a1022491a2021b91"),
            (0x118, "a0022491a1020091a2021291"),
            (0x134, "a0021291a1022d91a2022491"),
            (0x144, "a0022491a102099162020091"),
        )),
        (0x434, (
            (0x1dc, "800200918102129182020991"),
        )),
    ),
    "x86_64": (
        (0x2ad, (
            (0x276, "488d3c24488d7500488d13"),
        )),
        (0x1ec, (
            (0x54, "498dbc2480040000498db424400b0000498d1424"),
            (0x93, "498dbc2400090000498d3424498d942440020000"),
            (0x11d, "498d3c24498db42400090000498d9424c0060000"),
            (0x18e, "498dbc2400090000498d3424498d942480040000"),
            (0x1c0, "498dbc2480040000498db424400b0000498d942400090000"),
            (0x1d8, "498dbc2400090000498db42440020000488d13"),
        )),
        (0x619, (
            (0x361, "488d7d00488db580040000488d9540020000"),
        )),
    ),
    "riscv64": (
        (0xe8, (
            (0xa6, "0a85ca852686"),
        )),
        (0x1b2, (
            (0x54, "13850948856f938f0fb4b385f9014e86"),
            (0x80, "a54fa20f3385f901ce8513860924"),
            (0xf2, "4e85a54fa20fb385f9011386096c"),
            (0x152, "a54fa20f3385f901ce8513860948"),
            (0x17e, "13850948856f938f0fb4b385f901a54fa20f3386f901"),
            (0x190, "a54fa20f3385f901938509242686"),
        )),
        (0x1ac, (
            (0x104, "4a859305094813060924"),
        )),
    ),
}


def inspect(path, os_name, isa, children, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = chunks(path, entry, raw, isa, objdump)
    addresses = {}
    for child, report in children.items():
        wrapper = child in (rotate, subtract, add)
        size = child.SIZE[isa] if wrapper else child.SIZES[isa]
        address, child_bytes = region(os_name, path, isa, child.LEAF, size, nm)
        require(BINDER.sha256(child_bytes) == report["wrapper_sha256" if wrapper else "code_sha256"],
                f"{path}: {child.LEAF} differs from its checked image")
        addresses[child.LEAF] = address
    branches = calls(code, entry, isa)
    require([target for _, target in branches] == [addresses[child] for child in CALL_ORDER],
            f"{path}: unexpected ordered field callees")
    if isa == "riscv64":
        require(elf_executable_bytes(path, entry + SIZES[isa], 2) == bytes.fromhex("1300"),
                f"{path}: Fp12 product return fetch suffix differs")
    incoming = {}
    for symbol, (size, expected) in zip(PARENTS, INCOMING[isa], strict=True):
        parent, body = region(os_name, path, isa, symbol, size, nm)
        parent_code = chunks(path, parent, body, isa, objdump)
        sites = [off for off, target in calls(parent_code, parent, isa) if target == entry]
        require(sites == [site for site, _ in expected], f"{path}: {symbol} product call differs")
        for site, setup in expected:
            require(body[site-len(setup)//2:site].hex() == setup,
                    f"{path}: {symbol} product arguments differ")
        incoming[symbol] = expected
    return code, [site for site, _ in branches], [addresses[child.LEAF] - entry for child, _ in CALLEES], incoming


def object_provenance(obj, os_name, isa, code, sites, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    original_size = SIZES[isa] + (4 * len(CALL_ORDER) if isa == "riscv64" else 0)
    raw = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + original_size]
    require(len(raw) == original_size, f"{obj}: short wrapper object")
    relocations = relocs_at(obj, entry, original_size, section, objdump)
    expected_relocs = []
    expected = b"".join(code)
    for i, (site, callee) in reversed(tuple(enumerate(zip(sites, CALL_ORDER)))):
        if isa == "arm64" and os_name == "windows":
            expected_relocs.append((site, "IMAGE_REL_ARM64_BRANCH26", callee))
            expected = expected[:site] + bytes.fromhex("00000094") + expected[site + 4:]
        elif isa == "x86_64" and os_name in ("macos", "windows"):
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocs.append((site + 1, kind, callee))
            expected = expected[:site + 1] + bytes(4) + expected[site + 5:]
        elif isa == "riscv64":
            loc = site + 4 * i
            expected_relocs.extend(((loc, "R_RISCV_CALL_PLT", callee), (loc, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:site] + bytes.fromhex("97000000e7800000") + expected[site + 4:]
    require(sorted(relocations) == sorted(expected_relocs), f"{obj}: unexpected call relocation")
    require(raw == expected, f"{obj}: object differs outside approved relocation bytes")


def image_source(models):
    source = ["namespace Crypto.BlsFp12MulStandard"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"),
                        ("x86_64-sha", "x86Sha"), ("riscv64", "riscv")):
        code, sites, deltas, incoming = models[isa]
        source.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}",
                       f"def {prefix}ParentCalls : List (List Nat) := {[[i for i, _ in calls] for calls in incoming.values()]}"))
        for (_, name), delta in zip(CALLEES, deltas):
            source.append(f"def {prefix}{name}Delta : Int := {delta}")
        source.extend((f"def {prefix}Instructions : List (Array UInt8) := [",
                       ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]"
                                  for row in code),
                       "]"))
    source.extend(("", "def riscvReturnFetchSuffix : Array UInt8 := #[0x13, 0x00]"))
    return "\n".join(source + ["", "end Crypto.BlsFp12MulStandard", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    reports = {child: child.check(build, nm, root, objdump=objdump, lld=lld,
                                 lld_link=lld_link, ld64=ld64) for child, _ in CALLEES}

    require(len(reports[mul]) == 13 and all(set(r) == set(reports[mul]) for r in reports.values()),
            "Fp12 product requires the same thirteen profiles for every child")

    def inspect_isa(isa):
        # Use an independent member inventory per ISA. SHA profiles replace
        # sha256.o, and the x86 ADX profile also replaces bls12381.o.
        spec = importlib.util.spec_from_file_location("archive_inventory",
                                                      Path(__file__).with_name("check_arm64_artifacts.py"))
        inventory = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(inventory)
        baseline = inventory.CORE_OBJECTS
        results, wrappers = {}, {}
        with TemporaryDirectory(prefix="bls-fp12-mul-linked-") as scratch:
            for target in reports[mul]:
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
                code, sites, deltas, incoming = wrapper
                object_provenance(obj, os_name, isa, code, sites, nm, objdump)
                result = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(raw_archive),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites, "callee_deltas": deltas,
                    "parent_calls": {key: [[i, args] for i, args in calls] for key, calls in incoming.items()},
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
    require(len(results) == 13 and len(wrappers) == 4, "missing Fp12 product profiles")
    source = image_source(wrappers)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / MODEL).read_text() == source, "Fp12 product model differs from checked targets")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
