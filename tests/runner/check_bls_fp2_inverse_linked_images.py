"""Bind Fp2 inversion and its ordered field callees to all 13 linked profiles."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_add_standard_linked_images as add
import check_bls_fp_inverse_linked_images as inverse
import check_bls_fp_mul_standard_images as mul
import check_bls_fp_neg_standard_linked_images as neg
from check_arm64_artifacts import require
from check_bls_fp_sub_linked_images import relocs_at
from check_bls_fp_inverse_linked_images import BINDER, ROOT, chunks, region, relink
from check_bls_fp2_square_standard_linked_images import calls

LEAF = "crypto_bls_fp2_inverse"
MODEL = Path("lean/Models/BlsFp2InverseImage.lean")
SIZES = {isa: inverse.CALLERS[LEAF][isa] for isa in inverse.SIZES}
CALLEES = (mul, add, neg)
CALL_ORDER = (mul.LEAF, mul.LEAF, add.LEAF, inverse.LEAF, mul.LEAF, mul.LEAF, neg.LEAF)
CALLERS = {
    "crypto_bls_g2_affine": (1, {"arm64": 0x104, "x86_64": 0xC7, "riscv64": 0xA4}),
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


def inspect(path, os_name, isa, receipts, nm, objdump, accelerated):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = chunks(path, entry, raw, isa, objdump)
    targets = {}
    for child, record in zip(CALLEES, receipts):
        layout = mul.ACCELERATED_LAYOUT if child is mul and accelerated else child.LAYOUT
        address, raw = region(os_name, path, isa, child.LEAF, layout[isa][1], nm)
        require(BINDER.sha256(raw) == record["code_sha256"],
                f"{path}: {child.LEAF} differs from its checked image")
        constant = address + record["modulus_delta"]
        constants = mul.binder if child is mul else child
        if os_name == "linux":
            constants.elf_constant(path, constant)
        else:
            reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
            constants.section_constant(reader, path, isa, constant)
        targets[child.LEAF] = address
    address, raw = region(os_name, path, isa, inverse.LEAF, inverse.SIZES[isa], nm)
    require(BINDER.sha256(raw) == receipts[-1]["code_sha256"],
            f"{path}: Fp inverse differs from its checked image")
    targets[inverse.LEAF] = address
    branches = calls(code, entry, isa)
    require([target for _, target in branches] == [targets[child] for child in CALL_ORDER],
            f"{path}: unexpected ordered field callees")
    if isa == "riscv64":
        require(add.elf_executable_bytes(path, entry + SIZES[isa], 2) == b"\x01\x00",
                f"{path}: unexpected return fetch suffix")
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
        elif isa == "x86_64" and os_name in ("macos", "windows") and relocations:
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
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-sha", "x86Sha"),
                        ("riscv64", "riscv")):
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


def verify_profiles(build, nm, objdump, lld, lld_link, ld64, root):
    all_models, report = {}, {}
    multiplication = mul.check(build, nm, root)
    import check_bls_fp_inverse_standard_linked_images as scalar_inverse
    inversions = scalar_inverse.check(build, nm, root)
    leaves = (add, neg)
    baseline = [leaf.verify(build, nm, objdump, lld, lld_link, ld64) for leaf in leaves]
    for leaf, (_, images) in zip(leaves, baseline):
        require((root / leaf.IMAGE).read_text() == leaf.image_source(images),
                f"{leaf.LEAF}: linked scalar image differs from its checked source")
    with TemporaryDirectory(prefix="bls-fp2-inverse-linked-") as scratch:
        for accelerated in (False, True):
            if accelerated:
                fast = [leaf.verify(build, nm, objdump, lld, lld_link, ld64, accelerated=True)
                        for leaf in leaves]
                for leaf, (_, images), (_, original) in zip(leaves, fast, baseline):
                    require(all(original[isa] == image for isa, image in images.items()),
                            f"{leaf.LEAF}: accelerated scalar image differs")
                adds, negations = [receipt for receipt, _ in fast]
            else:
                adds, negations = [receipt for receipt, _ in baseline]
            for target in adds:
                os_name, isa = target.split("-", 1)
                name = target + ("-sha" if accelerated else "")
                directory = build / target
                adx = accelerated and isa == "x86_64"
                member_name = "bls12381x.o" if adx else "bls12381.o"
                obj = directory / member_name
                archive = directory / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                member, archive_bytes = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + neg.EXPORTED
                index = BINDER.archive_binding(os_name, archive_bytes, member, export.encode(), member_name)
                probe = Path(scratch) / name
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                receipts = (multiplication[name], adds[target], negations[target], inversions[name])
                model = inspect(probe, os_name, isa, receipts, nm, objdump, accelerated)
                key = isa + ("-sha" if adx else "")
                require(all_models.setdefault(key, model) == model, f"{name}: different linked wrapper")
                code, sites, deltas, callers = model
                object_provenance(obj, os_name, isa, code, sites, nm, objdump)
                runner_digest = {}
                if os_name != "macos":
                    runner = directory / ("runner" + ("-sha" if accelerated else "") +
                                          (".exe" if os_name == "windows" else ""))
                    require(inspect(runner, os_name, isa, receipts, nm, objdump, accelerated) == model,
                            f"{name}: runner differs from relink")
                    runner_digest = {"runner_sha256": BINDER.sha256(runner.read_bytes())}
                report[name] = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites,
                    "caller_sites": callers,
                    "callee_deltas": deltas,
                    **dict(zip((mul.LEAF, add.LEAF, neg.LEAF, inverse.LEAF), receipts)),
                    **runner_digest,
                }
    return report, all_models


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link",
          ld64="ld64.lld", generate=None):
    saved_members = add.artifacts.CORE_OBJECTS
    saved_mul_members = mul.binder.CORE_OBJECTS
    saved_mul_leaf, saved_mul_layout = mul.binder.LEAF, mul.binder.LAYOUT
    baseline_members = tuple(
        {"sha256x.o": "sha256.o", "bls12381x.o": "bls12381.o"}.get(member, member)
        for member in saved_members
    )
    add.artifacts.CORE_OBJECTS = baseline_members
    mul.binder.CORE_OBJECTS = baseline_members
    try:
        report, models = verify_profiles(build, nm, objdump, lld, lld_link, ld64, root)
    finally:
        add.artifacts.CORE_OBJECTS = saved_members
        mul.binder.CORE_OBJECTS = saved_mul_members
        mul.binder.LEAF, mul.binder.LAYOUT = saved_mul_leaf, saved_mul_layout
    source = image_source(models)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / MODEL).read_text() == source, "Fp2 inverse model differs from checked targets")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
