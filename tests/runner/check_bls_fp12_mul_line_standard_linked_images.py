"""Bind the Fp12 sparse line product, its four Fp2 callees and the Miller loop caller."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_add_standard_linked_images as add
import check_bls_fp2_mul_standard_linked_images as mul
import check_bls_fp2_mul_nr_standard_linked_images as nonresidue
import check_bls_fp2_sub_standard_linked_images as subtract
from check_arm64_artifacts import require
from check_bls_fp_sub_linked_images import EXPORTED, MEMBER, elf_executable_bytes, relocs_at
from check_bls_fp_inverse_linked_images import BINDER, ROOT, calls, chunks, region, relink

LEAF = "crypto_bls_fp12_mul_line"
MODEL = Path("lean/Models/BlsFp12MulLineStandardImage.lean")
SIZES = {"arm64": 0x2b0, "x86_64": 0x3db, "riscv64": 0x222}
CALLEES = ((mul, "Mul"), (nonresidue, "Nonresidue"), (subtract, "Sub"), (add, "Add"))
CALL_ORDER = tuple(child.LEAF for child in (
    mul, mul, add, add, mul, subtract, subtract, mul,
    nonresidue, add, mul, nonresidue, add, mul, nonresidue, add,
    mul, add, mul, add, mul, mul, add, add,
    mul, subtract, subtract, mul, add, mul, nonresidue, add,
    mul, nonresidue, add, mul, add, mul, add,
))
PARENTS = {
    "crypto_bls_miller_loop": (2, {"arm64": 0x298, "x86_64": 0x524, "riscv64": 0x186}),
}
SETUP = {
    "arm64": ([0x1e8, 0x248], "60020091c1020091c2820491"),
    "x86_64": ([0x46a, 0x4de], "488d3b498d7500498d9520010000"),
    "riscv64": ([0x126], "2685d28513060a12"),
}


def inspect(path, os_name, isa, children, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = chunks(path, entry, raw, isa, objdump)
    addresses = {}
    for child, report in children.items():
        wrapper = child in (add, subtract, nonresidue)
        size = child.SIZE[isa] if wrapper else child.SIZES[isa]
        address, child_bytes = region(os_name, path, isa, child.LEAF, size, nm)
        require(BINDER.sha256(child_bytes) == report["wrapper_sha256" if wrapper else "code_sha256"],
                f"{path}: {child.LEAF} differs from its checked image")
        addresses[child.LEAF] = address
    branches = calls(code, entry, isa)
    require([target for _, target in branches] == [addresses[child] for child in CALL_ORDER],
            f"{path}: unexpected ordered field callees")
    if isa == "riscv64":
        require(elf_executable_bytes(path, entry + SIZES[isa], 2) == bytes.fromhex("0100"),
                f"{path}: Fp12 sparse line product return fetch suffix differs")
    parents = {}
    for symbol, (count, sizes) in PARENTS.items():
        parent, parent_bytes = region(os_name, path, isa, symbol, sizes[isa], nm)
        parent_code = chunks(path, parent, parent_bytes, isa, objdump)
        incoming = [offset for offset, target in calls(parent_code, parent, isa) if target == entry]
        if isa == "riscv64":
            count = 1  # Both passes share the same linked call.
        require(len(incoming) == count, f"{path}: expected {count} {symbol} calls to {LEAF}")
        sites, setup = SETUP[isa]
        require(incoming == sites and all(parent_bytes[site - len(setup) // 2:site].hex() == setup
                                          for site in incoming),
                f"{path}: line product argument setup differs")
        parents[symbol] = (incoming, parent_code)
    return code, [site for site, _ in branches], [addresses[child.LEAF] - entry for child, _ in CALLEES], parents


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
    source = ["namespace Crypto.BlsFp12MulLineStandard"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"),
                        ("x86_64-sha", "x86Sha"), ("riscv64", "riscv")):
        code, sites, deltas, parents = models[isa]
        source.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for (_, name), delta in zip(CALLEES, deltas):
            source.append(f"def {prefix}{name}Delta : Int := {delta}")
        images = [("Instructions", code)]
        for symbol, (offsets, body) in parents.items():
            key = symbol.split("_")[-1].title()
            source.append(f"def {prefix}{key}ParentCalls : List Nat := {offsets}")
            images.append((key + "ParentInstructions", body))
        for suffix, instructions in images:
            source.extend((f"def {prefix}{suffix} : List (Array UInt8) := [",
                           ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]"
                                      for row in instructions),
                           "]"))
    source.extend(("", "def riscvReturnFetchSuffix : Array UInt8 := #[0x00, 0x00]"))
    return "\n".join(source + ["", "end Crypto.BlsFp12MulLineStandard", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    reports = {child: child.check(build, nm, root, objdump=objdump, lld=lld,
                                 lld_link=lld_link, ld64=ld64) for child, _ in CALLEES}

    require(len(reports[mul]) == 13 and all(set(r) == set(reports[mul]) for r in reports.values()),
            "Fp12 sparse line product requires the same thirteen profiles for every child")

    def inspect_isa(isa):
        # Use an independent member inventory per ISA. SHA profiles replace
        # sha256.o, and the x86 ADX profile also replaces bls12381.o.
        spec = importlib.util.spec_from_file_location("archive_inventory",
                                                      Path(__file__).with_name("check_arm64_artifacts.py"))
        inventory = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(inventory)
        baseline = inventory.CORE_OBJECTS
        results, wrappers = {}, {}
        with TemporaryDirectory(prefix="bls-fp6-mul-linked-") as scratch:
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
                code, sites, deltas, parents = wrapper
                object_provenance(obj, os_name, isa, code, sites, nm, objdump)
                result = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(raw_archive),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites, "callee_deltas": deltas,
                    "parents": {key: {"call_sites": offsets, "code_sha256": BINDER.sha256(b"".join(body))}
                                for key, (offsets, body) in parents.items()},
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
    require(len(results) == 13 and len(wrappers) == 4, "missing Fp12 sparse line product profiles")
    source = image_source(wrappers)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / MODEL).read_text() == source, "Fp12 sparse line product model differs from checked targets")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
