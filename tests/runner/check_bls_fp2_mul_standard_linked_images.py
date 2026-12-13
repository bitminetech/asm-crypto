"""Bind the linked Fp2 multiplication and its Fp addition, subtraction and Montgomery multiplication."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_add_standard_linked_images as add
import check_bls_fp_mul_standard_images as mul
import check_bls_fp_sub_standard_linked_images as sub
import check_bls_fp6_neg_linked_images as linked
from check_arm64_artifacts import require
from check_bls_fp2_mul_linked_images import table_addresses
from check_bls_fp_mul_linked_images import CONSTANT as FP_RECORD, P as FP_PRIME

BINDER = linked.BINDER
LEAF = "crypto_bls_fp2_mul"
MODEL = "lean/Models/BlsFp2MulStandardImage.lean"
SIZES = {"arm64": 0x1270, "x86_64": 0xC6, "riscv64": 0x78}
CALLEES = (add, sub, mul)
CALL_ORDER = (add, add, mul, mul, mul, sub, sub, sub)


def calls(code, entry, isa):
    if isa != "arm64":
        return linked.calls(code, entry, isa)
    result = []
    for i, instruction in enumerate(code):
        word = int.from_bytes(instruction, "little")
        if word >> 26 == 0x25:
            site = 4 * i
            result.append((site, entry + site + 4 * sub.signed(word & 0x3FFFFFF, 26)))
    return result


def inspect(path, os_name, isa, nm, objdump, accelerated):
    entry, raw = linked.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = sub.chunks(path, entry, raw, isa, objdump)
    if isa == "arm64":
        references = table_addresses(code, entry)
        expected_records = (FP_RECORD, (FP_PRIME * FP_PRIME).to_bytes(96, "little"))
        for (_, _, address), expected in zip(references, expected_records):
            if os_name == "linux":
                actual = sub.elf_executable_bytes(path, address, len(expected))
            else:
                reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
                actual = reader(path, isa, address, len(expected), leaf="Fp2 multiplication literal")
            require(actual == expected, f"{path}: incorrect Fp2 multiplication literal")
        return code, [], [], [address - entry for _, _, address in references], b""
    targets = {}
    for binder in CALLEES:
        layout = mul.ACCELERATED_LAYOUT if binder is mul and accelerated else binder.LAYOUT
        address, _ = linked.region(os_name, path, isa, binder.LEAF, layout[isa][1], nm)
        targets[binder] = address
    branches = calls(code, entry, isa)
    require([target for _, target in branches] == [targets[child] for child in CALL_ORDER],
            f"{path}: unexpected ordered scalar callees")
    suffix = sub.elf_executable_bytes(path, entry + SIZES[isa], 2) if isa == "riscv64" else b""
    if isa == "riscv64":
        require(suffix == bytes.fromhex("0100"), f"{path}: unexpected return fetch suffix")
    return code, [site for site, _ in branches], [targets[child] - entry for child in CALLEES], [], suffix


def object_provenance(obj, os_name, isa, code, sites, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    original_size = SIZES[isa] + (4 * len(CALL_ORDER) if isa == "riscv64" else 0)
    raw = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + original_size]
    require(len(raw) == original_size, f"{obj}: short wrapper object")
    relocations = sub.relocs_at(obj, entry, original_size, section, objdump)
    expected_relocs = []
    expected = b"".join(code)
    for i, (site, callee) in reversed(tuple(enumerate(zip(sites, CALL_ORDER)))):
        if isa == "arm64" and os_name == "windows":
            expected_relocs.append((site, "IMAGE_REL_ARM64_BRANCH26", callee.LEAF))
            expected = expected[:site] + bytes.fromhex("00000094") + expected[site + 4:]
        elif isa == "x86_64" and os_name in ("macos", "windows") and relocations:
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocs.append((site + 1, kind, callee.LEAF))
            expected = expected[:site + 1] + bytes(4) + expected[site + 5:]
        elif isa == "riscv64":
            loc = site + 4 * i
            expected_relocs.extend(((loc, "R_RISCV_CALL_PLT", callee.LEAF), (loc, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:site] + bytes.fromhex("97000000e7800000") + expected[site + 4:]
    require(sorted(relocations) == sorted(expected_relocs), f"{obj}: unexpected call relocation")
    require(raw == expected, f"{obj}: object differs outside approved relocation bytes")


def byte_array(data):
    return "#[" + ", ".join(f"0x{byte:02x}" for byte in data) + "]"


def image_source(models):
    source = ["namespace Crypto.BlsFp2MulStandard.Image"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-sha", "x86Sha"), ("riscv64", "riscv")):
        code, sites, deltas, tables, _ = models[isa]
        if isa == "arm64":
            source.extend(["", f"def arm64ModulusOffset : Nat := {tables[0]}",
                           f"def arm64ModulusSquaredOffset : Nat := {tables[1]}"])
        else:
            source.extend(["", f"def {name}CallOffsets : List Nat := {sites}",
                           f"def {name}AddDelta : Int := {deltas[0]}",
                           f"def {name}SubDelta : Int := {deltas[1]}",
                           f"def {name}MulDelta : Int := {deltas[2]}"])
        source.extend(["", f"def {name}Instructions : List (Array UInt8) := ["])
        source.extend("  " + byte_array(instruction) + "," for instruction in code[:-1])
        source.extend(("  " + byte_array(code[-1]), "]"))
    suffix = byte_array(models["riscv64"][4])
    return "\n".join(source + ["", f"def riscvReturnFetchSuffix : Array UInt8 := {suffix}",
                              "", "end Crypto.BlsFp2MulStandard.Image", ""])


def verify_profiles(build, nm, objdump, lld, lld_link, ld64, root):
    all_models = {}
    report = {}
    multiplication = mul.check(build, nm, root)
    with TemporaryDirectory() as scratch:
        for accelerated in (False, True):
            receipts = [callee.verify(build, nm, objdump, lld, lld_link, ld64,
                                      accelerated=accelerated)[0] for callee in (add, sub)]
            for target in receipts[0]:
                os_name, isa = target.split("-", 1)
                name = target + ("-sha" if accelerated else "")
                directory = build / target
                member_name = "bls12381x.o" if accelerated and isa == "x86_64" else "bls12381.o"
                obj = directory / member_name
                archive = directory / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                member, archive_bytes = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + sub.EXPORTED
                index = BINDER.archive_binding(os_name, archive_bytes, member, export.encode(), member_name)
                probe = Path(scratch) / name
                linked.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, nm, objdump, accelerated)
                code, sites, deltas, tables, suffix = model
                key = isa + ("-sha" if accelerated and isa == "x86_64" else "")
                require(all_models.setdefault(key, model) == model,
                        f"{name}: different linked wrapper")
                object_provenance(obj, os_name, isa, code, sites, nm, objdump)
                runner_digest = {}
                if os_name != "macos":
                    runner = directory / ("runner" + ("-sha" if accelerated else "") +
                                          (".exe" if os_name == "windows" else ""))
                    require(inspect(runner, os_name, isa, nm, objdump, accelerated) == model,
                            f"{name}: runner differs")
                    runner_digest = {"runner_sha256": BINDER.sha256(runner.read_bytes())}
                report[name] = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites,
                    "literal_deltas": tables,
                    "return_fetch_suffix": suffix.hex(),
                    "callee_deltas": deltas,
                    "fp_add": receipts[0][target],
                    "fp_sub": receipts[1][target],
                    "fp_mul": multiplication[name],
                    **runner_digest,
                }
    return report, all_models


def verify(build, nm, objdump, lld, lld_link, ld64, root=ROOT):
    # The scalar add and subtract binders switch the shared archive parser to
    # each profile's member set. Restore the caller's set on every exit.
    saved_members = add.artifacts.CORE_OBJECTS
    saved_mul_members = mul.binder.CORE_OBJECTS
    baseline_members = tuple(
        {"sha256x.o": "sha256.o", "bls12381x.o": "bls12381.o"}.get(member, member)
        for member in saved_members
    )
    add.artifacts.CORE_OBJECTS = baseline_members
    mul.binder.CORE_OBJECTS = baseline_members
    try:
        return verify_profiles(build, nm, objdump, lld, lld_link, ld64, root)
    finally:
        add.artifacts.CORE_OBJECTS = saved_members
        mul.binder.CORE_OBJECTS = saved_mul_members


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    report, models = verify(build, nm, objdump, lld, lld_link, ld64, root)
    require((root / MODEL).read_text() == image_source(models), "Fp2 multiplication linked model differs")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, model = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        args.generate.write_text(image_source(model))
    else:
        report = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(report, indent=2, sort_keys=True))
