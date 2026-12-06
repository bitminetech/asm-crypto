"""Bind Fp2 inversion and its ordered field callees to the seven linked artifacts."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_add_linked_images as add
import check_bls_fp_inverse_linked_images as inverse
import check_bls_fp_mul_linked_images as mul
import check_bls_fp_neg_linked_images as neg
from check_arm64_artifacts import require
from check_bls_fp_sub_linked_images import relocs_at
from check_bls_fp_inverse_linked_images import BINDER, ROOT, calls, chunks, region, relink

LEAF = "crypto_bls_fp2_inverse"
MODEL = Path("lean/Models/BlsFp2InverseImage.lean")
SIZES = {isa: inverse.CALLERS[LEAF][isa] for isa in inverse.SIZES}
CALLEES = (mul, add, neg)
CALL_ORDER = (mul.LEAF, mul.LEAF, add.LEAF, inverse.LEAF, mul.LEAF, mul.LEAF, neg.LEAF)
CALLERS = {
    "crypto_bls_g2_affine": (1, {"arm64": 0x13C, "x86_64": 0x1A8, "riscv64": 0xBC}),
    "crypto_bls_simple_swu": (3, {"arm64": 0x2AC, "x86_64": 0x4B5, "riscv64": 0x1EA}),
    "crypto_bls_iso_map_g2": (2, {"arm64": 0x37C, "x86_64": 0x54B, "riscv64": 0x2B8}),
    "crypto_bls_fp6_inverse": (1, {"arm64": 0x18C, "x86_64": 0x210, "riscv64": 0x146}),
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


def inspect(path, os_name, isa, models, inverse_record, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = chunks(path, entry, raw, isa, objdump)
    targets = {}
    for child, model in zip(CALLEES, models):
        child_code, modulus_delta = model[isa]
        address, data = region(os_name, path, isa, child.LEAF, len(b"".join(child_code)), nm)
        require(data == b"".join(child_code), f"{path}: {child.LEAF} differs from its checked image")
        if os_name == "linux":
            child.elf_constant(path, address + modulus_delta)
        else:
            read = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
            child.section_constant(read, path, isa, address + modulus_delta)
        targets[child.LEAF] = address
    address, raw = region(os_name, path, isa, inverse.LEAF, inverse.SIZES[isa], nm)
    require(BINDER.sha256(raw) == inverse_record["code_sha256"],
            f"{path}: Fp inverse differs from its checked image")
    targets[inverse.LEAF] = address
    branches = calls(code, entry, isa)
    require([target for _, target in branches] == [targets[child] for child in CALL_ORDER],
            f"{path}: unexpected ordered field callees")
    if isa == "riscv64":
        add.elf_executable_bytes(path, entry + SIZES[isa], 2)
    return (code, [site for site, _ in branches],
            [targets[child] - entry for child in (mul.LEAF, add.LEAF, inverse.LEAF, neg.LEAF)],
            public_call_sites(path, os_name, isa, entry, nm, objdump))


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
    source = ["namespace Crypto.BlsFp2Inverse"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, deltas, callers = models[isa]
        source.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for name, delta in zip(("Mul", "Add", "Inverse", "Neg"), deltas):
            source.append(f"def {prefix}{name}Delta : Int := {delta}")
        source.extend((f"def {prefix}Instructions : List (Array UInt8) := [",
                       ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]" for row in code),
                       "]"))
        for name, bindings in callers.items():
            suffix = "".join(part.title() for part in name.removeprefix("crypto_").split("_"))
            data = ", ".join(f'({site}, "{raw}")' for site, raw in bindings)
            source.append(f"def {prefix}{suffix}Calls : List (Nat × String) := [{data}]")
    return "\n".join(source + ["", "end Crypto.BlsFp2Inverse", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    inv = inverse.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    checks = [child.verify(build, nm, objdump, lld, lld_link, ld64) for child in CALLEES]
    models = [model for _, model in checks]
    for child, model in zip(CALLEES, models):
        require((root / child.IMAGE).read_text() == child.image_source(model), f"{child.LEAF} model differs")
    results, wrappers = {}, {}
    with TemporaryDirectory(prefix="bls-fp2-inverse-linked-") as scratch:
        for isa in SIZES:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                folder = build / target
                obj, archive = folder / mul.MEMBER, folder / "libasm-crypto.a"
                member, raw_archive = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + mul.EXPORTED
                require(BINDER.archive_object(raw_archive, mul.MEMBER) == member,
                        f"{target}: archive member differs from the object")
                index = BINDER.archive_binding(os_name, raw_archive, member, export.encode(), mul.MEMBER)
                probe = Path(scratch) / target
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                wrapper = inspect(probe, os_name, isa, models, inv[target], nm, objdump)
                require(wrappers.setdefault(isa, wrapper) == wrapper, f"{target}: different linked wrapper")
                code, sites, deltas, callers = wrapper
                object_provenance(obj, os_name, isa, code, sites, nm, objdump)
                result = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(raw_archive),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites, "callee_deltas": deltas, "caller_sites": callers,
                    **{child.LEAF: checked[target] for child, (checked, _) in zip(CALLEES, checks)},
                    inverse.LEAF: inv[target],
                }
                if os_name != "macos":
                    runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(runner, os_name, isa, models, inv[target], nm, objdump) == wrapper,
                            f"{target}: runner differs from relink")
                    result["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                results[target] = result
    source = image_source(wrappers)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / MODEL).read_text() == source, "Fp2 inverse model differs from checked targets")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
