"""Bind the linked G2 affine wrapper and its field calls on each target."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_inverse_linked_images as inverse
import check_bls_fp2_mul_linked_images as multiply
import check_bls_fp2_square_linked_images as square
from check_arm64_artifacts import require
from check_bls_fp_inverse_linked_images import BINDER, ROOT, calls, chunks, region, relink
from check_bls_fp_sub_linked_images import EXPORTED, MEMBER, elf_executable_bytes, relocs_at

ENTRY = "crypto_bls_g2_affine"
MODEL = Path("lean/Models/BlsG2AffineImage.lean")
SIZES = inverse.CALLERS[ENTRY][1]
CHILDREN = ((inverse, "Inverse"), (square, "Square"), (multiply, "Multiply"))
CALL_ORDER = (inverse.LEAF, square.LEAF, multiply.LEAF, multiply.LEAF, multiply.LEAF)


def inspect(path, platform, isa, child_reports, nm, objdump):
    entry, raw = region(platform, path, isa, ENTRY, SIZES[isa], nm)
    instructions = chunks(path, entry, raw, isa, objdump)
    destinations = {}
    for child, _ in CHILDREN:
        address, code = region(platform, path, isa, child.LEAF, child.SIZES[isa], nm)
        require(BINDER.sha256(code) == child_reports[child]["code_sha256"],
                f"{path}: {child.LEAF} differs from the checked implementation")
        destinations[child.LEAF] = address
    edges = calls(instructions, entry, isa)
    require([destination for _, destination in edges] == [destinations[name] for name in CALL_ORDER],
            f"{path}: unexpected G2 affine call targets")
    if isa == "riscv64":
        elf_executable_bytes(path, entry + len(raw), 2)
    return instructions, [offset for offset, _ in edges], [
        destinations[child.LEAF] - entry for child, _ in CHILDREN]


def check_relocations(path, platform, isa, instructions, sites, nm, objdump):
    section = "__text" if platform == "macos" else ".text"
    entry, _ = BINDER.symbol(path, nm, leaf=ENTRY)
    object_size = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    object_bytes = bytes(BINDER.object_text(objdump, path, section))[entry:entry + object_size]
    expected_bytes = b"".join(instructions)
    expected_relocations = []
    for index, (site, target) in reversed(tuple(enumerate(zip(sites, CALL_ORDER)))):
        if isa == "arm64" and platform == "windows":
            expected_relocations.append((site, "IMAGE_REL_ARM64_BRANCH26", target))
            expected_bytes = expected_bytes[:site] + bytes.fromhex("00000094") + expected_bytes[site + 4:]
        elif isa == "x86_64" and platform in ("macos", "windows"):
            kind = "X86_64_RELOC_BRANCH" if platform == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocations.append((site + 1, kind, target))
            expected_bytes = expected_bytes[:site + 1] + bytes(4) + expected_bytes[site + 5:]
        elif isa == "riscv64":
            offset = site + 4 * index
            expected_relocations.extend(((offset, "R_RISCV_CALL_PLT", target), (offset, "R_RISCV_RELAX", "*ABS*")))
            expected_bytes = expected_bytes[:site] + bytes.fromhex("97000000e7800000") + expected_bytes[site + 4:]
    require(sorted(relocs_at(path, entry, object_size, section, objdump)) == sorted(expected_relocations),
            f"{path}: unexpected G2 affine relocations")
    require(object_bytes == expected_bytes, f"{path}: object differs outside the checked relocations")


def image_source(models):
    source = ["namespace Crypto.BlsG2Affine"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        instructions, sites, deltas = models[isa]
        source.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for (_, child), delta in zip(CHILDREN, deltas):
            source.append(f"def {prefix}{child}Delta : Int := {delta}")
        source.extend((f"def {prefix}Instructions : List (Array UInt8) := [",
                       ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]"
                                  for row in instructions),
                       "]"))
    return "\n".join(source + ["", "end Crypto.BlsG2Affine", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    reports = {child: child.check(build, nm, root, objdump=objdump, lld=lld,
                                 lld_link=lld_link, ld64=ld64) for child, _ in CHILDREN}
    results, models = {}, {}
    with TemporaryDirectory(prefix="bls-g2-affine-linked-") as scratch:
        for isa in SIZES:
            platforms = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for platform in platforms:
                target = f"{platform}-{isa}"
                folder = build / target
                obj = folder / MEMBER
                archive = folder / "libasm-crypto.a"
                member, library = obj.read_bytes(), archive.read_bytes()
                export = ("_" if platform == "macos" else "") + EXPORTED
                require(BINDER.archive_object(library, MEMBER) == member, f"{target}: archive member differs")
                index = BINDER.archive_binding(platform, library, member, export.encode(), MEMBER)
                probe = Path(scratch) / target
                relink(isa, platform, archive, probe, export, lld, lld_link, ld64)
                children = {child: report[target] for child, report in reports.items()}
                wrapper = inspect(probe, platform, isa, children, nm, objdump)
                require(models.setdefault(isa, wrapper) == wrapper, f"{target}: different linked G2 affine code")
                instructions, sites, deltas = wrapper
                check_relocations(obj, platform, isa, instructions, sites, nm, objdump)
                receipt = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(library),
                    "object_sha256": BINDER.sha256(member),
                    "code_sha256": BINDER.sha256(b"".join(instructions)),
                    "call_sites": sites,
                    "callee_deltas": deltas,
                    "callee_code_sha256": {child.LEAF: report["code_sha256"] for child, report in children.items()},
                }
                if platform != "macos":
                    runner = folder / ("runner.exe" if platform == "windows" else "runner")
                    require(inspect(runner, platform, isa, children, nm, objdump) == wrapper,
                            f"{target}: runner differs from the checked code")
                    receipt["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                results[target] = receipt
    source = image_source(models)
    if generate is None:
        require((root / MODEL).read_text() == source, "G2 affine model differs from the linked targets")
    else:
        generate.write_text(source)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
