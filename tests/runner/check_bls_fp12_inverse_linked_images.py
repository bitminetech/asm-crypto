"""Bind the Fp12 inverse, its checked Fp6 callees and the final exponentiation call."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp6_inverse_linked_images as inverse
import check_bls_fp6_mul_standard_linked_images as mul
import check_bls_fp6_mul_v_standard_linked_images as rotate
import check_bls_fp6_neg_standard_linked_images as neg
import check_bls_fp6_sub_standard_linked_images as subtract
from check_arm64_artifacts import require
from check_bls_fp_sub_linked_images import EXPORTED, MEMBER, elf_executable_bytes, relocs_at
from check_bls_fp_inverse_linked_images import BINDER, ROOT, calls, chunks, region, relink

LEAF = "crypto_bls_fp12_inverse"
MODEL = Path("lean/Models/BlsFp12InverseImage.lean")
SIZES = inverse.PARENT_SIZES
CALLEES = ((mul, "Mul"), (rotate, "Rotate"), (subtract, "Sub"), (inverse, "Inverse"), (neg, "Neg"))
CALL_ORDER = tuple(child.LEAF for child in (mul, mul, rotate, subtract, inverse, mul, neg, mul))
PARENT = "crypto_bls_final_exponentiation"
# Final exponentiation passes f and its disjoint FE_U work slot. Bind only the
# argument setup and call, which have identical encodings across link formats.
PARENT_CALL = {"arm64": 0x34, "x86_64": 0x2A, "riscv64": 0x36}
ARGUMENT_SETUP = {
    "arm64": bytes.fromhex("80020091a1022d91"),
    "x86_64": bytes.fromhex("488d7d00498db424400b0000"),
    "riscv64": bytes.fromhex("4a85856f938f0fb4b385f901"),
}


def inspect(path, os_name, isa, children, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = chunks(path, entry, raw, isa, objdump)
    addresses = {}
    for child, report in children.items():
        wrapper = child in (rotate, subtract)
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
                f"{path}: Fp12 inverse return fetch suffix differs")
    site = PARENT_CALL[isa]
    call_size = 5 if isa == "x86_64" else 4
    prefix_size = site + call_size
    if os_name == "linux":
        parent, size = BINDER.symbol(path, nm, leaf=PARENT, elf=True)
        require(size >= prefix_size, f"{path}: truncated final exponentiation function")
        parent_prefix = elf_executable_bytes(path, parent, prefix_size)
    else:
        parent, parent_prefix = region(os_name, path, isa, PARENT, prefix_size, nm)
    setup = ARGUMENT_SETUP[isa]
    require(parent_prefix[site - len(setup):site] == setup,
            f"{path}: final exponentiation uses different inverse arguments")
    call_bytes = parent_prefix[site:]
    require(calls([call_bytes], parent + site, isa) == [(0, entry)],
            f"{path}: final exponentiation calls a different target")
    return code, [site for site, _ in branches], [addresses[child.LEAF] - entry for child, _ in CALLEES], site, setup + call_bytes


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
    source = ["namespace Crypto.BlsFp12Inverse"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"),
                        ("x86_64-sha", "x86Sha"), ("riscv64", "riscv")):
        code, sites, deltas, parent_site, setup = models[isa]
        source.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}",
                       f"def {prefix}ParentCall : Nat := {parent_site}"))
        for (_, name), delta in zip(CALLEES, deltas):
            source.append(f"def {prefix}{name}Delta : Int := {delta}")
        source.extend((f"def {prefix}Instructions : List (Array UInt8) := [",
                       ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]"
                                  for row in code),
                       "]"))
        source.append(f"def {prefix}ParentSetup : Array UInt8 := #[" +
                      ", ".join(f"0x{byte:02x}" for byte in setup) + "]")
    source.extend(("", "def riscvReturnFetchSuffix : Array UInt8 := #[0x13, 0x00]"))
    return "\n".join(source + ["", "end Crypto.BlsFp12Inverse", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    reports = {child: child.check(build, nm, root, objdump=objdump, lld=lld,
                                 lld_link=lld_link, ld64=ld64) for child, _ in CALLEES}

    accelerated = neg.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link,
                            ld64=ld64, accelerated=True)
    reports[neg].update({target + "-sha": detail for target, detail in accelerated.items()})
    require(len(reports[mul]) == 13 and all(set(r) == set(reports[mul]) for r in reports.values()),
            "Fp12 inverse requires the same thirteen profiles for every child")

    def inspect_isa(isa):
        # Use an independent member inventory per ISA. SHA profiles replace
        # sha256.o, and the x86 ADX profile also replaces bls12381.o.
        spec = importlib.util.spec_from_file_location("archive_inventory",
                                                      Path(__file__).with_name("check_arm64_artifacts.py"))
        inventory = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(inventory)
        baseline = inventory.CORE_OBJECTS
        results, wrappers = {}, {}
        with TemporaryDirectory(prefix="bls-fp12-inverse-linked-") as scratch:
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
                code, sites, deltas, parent_site, setup = wrapper
                object_provenance(obj, os_name, isa, code, sites, nm, objdump)
                result = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(raw_archive),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites, "callee_deltas": deltas,
                    "parent_call": parent_site, "parent_setup": setup.hex(),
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
    require(len(results) == 13 and len(wrappers) == 4, "missing Fp12 inverse profiles")
    source = image_source(wrappers)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / MODEL).read_text() == source, "Fp12 inverse model differs from checked targets")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
