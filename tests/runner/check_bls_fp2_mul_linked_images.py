"""Bind the baseline Fp2 multiplier, its ARM64 tables, and its scalar callees."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_add_linked_images as add
import check_bls_fp_mul_linked_images as mul
import check_bls_fp_sub_linked_images as sub
import check_bls_fp6_neg_linked_images as linked
from check_arm64_artifacts import require

ROOT = Path(__file__).resolve().parents[2]
BINDER = linked.BINDER
LEAF = "crypto_bls_fp2_mul"
MODEL = "lean/Models/BlsFp2MulImage.lean"
SIZES = {"arm64": 4716, "x86_64": 292, "riscv64": 180}
CALLEES = (mul, add, sub)
CALL_ORDER = (mul, mul, add, add, mul, sub, sub, sub)


def table_addresses(code, entry):
    hits = []
    for site, instruction in enumerate(code):
        op = int.from_bytes(instruction, "little")
        if op & 0x9f000000 == 0x10000000:
            immediate = ((op >> 5) & 0x7ffff) * 4 + ((op >> 29) & 3)
            offset = site * 4
            hits.append((op & 31, offset, entry + offset + sub.signed(immediate, 21)))
    require([register for register, _, _ in hits] == [27, 1], "Unexpected ADR table references")
    return hits


def inspect(path, os_name, isa, parents, nm, objdump):
    entry, raw = linked.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = sub.chunks(path, entry, raw, isa, objdump)
    if isa == "arm64":
        addresses = table_addresses(code, entry)
        reader = {"linux": mul.elf_executable_bytes, "macos": BINDER.macho_code_at,
                  "windows": BINDER.pe_code_at}[os_name]
        records = (mul.CONSTANT, (mul.P * mul.P).to_bytes(96, "little"))
        for (_, _, address), expected in zip(addresses, records):
            if os_name == "linux":
                actual = reader(path, address, len(expected))
            else:
                actual = reader(path, isa, address, len(expected), leaf="Fp2 constant table")
            require(actual == expected, f"{path}: incorrect ARM64 Fp2 constant table")
        return code, [], [], [(site, addr - entry) for _, site, addr in addresses]
    targets = {}
    for child, parent in zip(CALLEES, parents):
        expected_code, displacement = parent[isa]
        address, actual_code = linked.region(os_name, path, isa, child.LEAF, child.LAYOUT[isa][1], nm)
        require(actual_code == b"".join(expected_code), f"{path}: mismatched {child.LEAF} image")
        targets[child] = address
        if os_name == "linux":
            child.elf_constant(path, address + displacement)
        else:
            get = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
            child.section_constant(get, path, isa, address + displacement)
        if isa == "riscv64":
            sub.elf_executable_bytes(path, address + len(actual_code), 2)
    branches = linked.calls(code, entry, isa)
    require([target for _, target in branches] == [targets[callee] for callee in CALL_ORDER],
            f"{path}: incorrect ordered Fp2 multiplication call targets")
    if isa == "riscv64":
        sub.elf_executable_bytes(path, entry + SIZES[isa], 2)
    return code, [site for site, _ in branches], [targets[callee] - entry for callee in CALLEES], []


def object_provenance(obj, os_name, isa, code, sites, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    width = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    raw = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + width]
    expected_relocs = []
    expected = b"".join(code)
    for index, (site, callee) in reversed(tuple(enumerate(zip(sites, CALL_ORDER)))):
        if isa == "x86_64" and os_name in ("macos", "windows"):
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocs.append((site + 1, kind, callee.LEAF))
            expected = expected[:site + 1] + bytes(4) + expected[site + 5:]
        elif isa == "riscv64":
            loc = site + 4 * index
            expected_relocs.extend(((loc, "R_RISCV_CALL_PLT", callee.LEAF), (loc, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:site] + bytes.fromhex("97000000e7800000") + expected[site + 4:]
    require(sorted(sub.relocs_at(obj, entry, width, section, objdump)) == sorted(expected_relocs),
            f"{obj}: unrecognized relocation at Fp2 multiplication")
    require(raw == expected, f"{obj}: unexpected bytes outside the checked call relocations")


def image_source(models):
    lines = ["namespace Crypto.BlsFp2Mul"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, targets, tables = models[isa]
        if isa == "arm64":
            lines.extend(["", f"def arm64ModulusOffset : Nat := {tables[0][1]}",
                          f"def arm64ModulusSquaredOffset : Nat := {tables[1][1]}"])
            octets = [f"0x{word:02x}" for instruction in code for word in instruction]
            lines.extend(["def arm64Bytes : Array UInt8 := #[",
                          ",\n".join("  " + ", ".join(octets[k:k + 24]) for k in range(0, len(octets), 24)),
                          "]", ""])
        else:
            lines.extend(["", f"def {name}CallOffsets : List Nat := {sites}",
                          f"def {name}MulDelta : Int := {targets[0]}",
                          f"def {name}AddDelta : Int := {targets[1]}",
                          f"def {name}SubDelta : Int := {targets[2]}"])
        lines.append(f"def {name}Instructions : List (Array UInt8) := [")
        chunks = ["  #[" + ", ".join(f"0x{word:02x}" for word in instruction) + "]" for instruction in code]
        lines.extend([",\n".join(chunks), "]"])
    return "\n".join(lines + ["", "end Crypto.BlsFp2Mul", ""])


def verify(build, nm, objdump, lld, lld_link, ld64):
    proofs = [c.verify(build, nm, objdump, lld, lld_link, ld64) for c in CALLEES]
    parents = [model for _, model in proofs]
    models, report = {}, {}
    with TemporaryDirectory() as temporary:
        for isa in SIZES:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                folder = build / target
                obj, archive = folder / sub.MEMBER, folder / "libasm-crypto.a"
                export = ("_" if os_name == "macos" else "") + sub.EXPORTED
                index = BINDER.archive_binding(os_name, archive.read_bytes(), obj.read_bytes(), export.encode(), sub.MEMBER)
                probe = Path(temporary) / target
                linked.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, parents, nm, objdump)
                require(models.setdefault(isa, model) == model, f"{target}: inconsistent Fp2 multiplication image")
                object_provenance(obj, os_name, isa, model[0], model[1], nm, objdump)
                runner = {}
                if os_name != "macos":
                    path = folder / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(path, os_name, isa, parents, nm, objdump) == model, f"{target}: runner image differs")
                    runner = {"runner_sha256": BINDER.sha256(path.read_bytes())}
                report[target] = {"archive_member_entry": index, "archive_sha256": BINDER.sha256(archive.read_bytes()),
                                  "object_sha256": BINDER.sha256(obj.read_bytes()), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                                  "code_sha256": BINDER.sha256(b"".join(model[0])), "call_sites": model[1],
                                  "callee_deltas": model[2], "tables": model[3], **runner}
    return report, models, parents


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    report, models, parents = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / MODEL).read_text() == image_source(models), "Fp2 multiplication image differs from Lean")
    for binder, parent in zip(CALLEES, parents):
        require((root / binder.IMAGE).read_text() == binder.image_source(parent), f"{binder.LEAF} differs from Lean")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, models, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        args.generate.write_text(image_source(models))
    else:
        report = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(report, indent=2, sort_keys=True))
