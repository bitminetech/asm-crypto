"""Bind the linked G2 affine wrapper and its field calls on each target."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_inverse_linked_images as inverse
import check_bls_fp2_mul_standard_linked_images as multiply
import check_bls_fp2_square_standard_linked_images as square
from check_arm64_artifacts import require
from check_bls_fp_inverse_linked_images import BINDER, ROOT, calls, chunks, region, relink
from check_bls_fp_sub_linked_images import EXPORTED, MEMBER, elf_executable_bytes, relocs_at

ENTRY = "crypto_bls_g2_affine"
MODEL = Path("lean/Models/BlsG2AffineImage.lean")
SIZES = inverse.CALLERS[ENTRY][1]
CHILDREN = ((inverse, "Inverse"), (square, "Square"), (multiply, "Multiply"))
PROFILES = {"arm64": "arm64", "x86_64": "x86", "x86_64-sha": "x86Sha", "riscv64": "riscv"}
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
    suffix = elf_executable_bytes(path, entry + len(raw), 2) if isa == "riscv64" else b""
    return instructions, [offset for offset, _ in edges], [
        destinations[child.LEAF] - entry for child, _ in CHILDREN], suffix


def check_relocations(path, platform, isa, instructions, sites, nm, objdump):
    section = "__text" if platform == "macos" else ".text"
    entry, _ = BINDER.symbol(path, nm, leaf=ENTRY)
    object_size = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    object_bytes = bytes(BINDER.object_text(objdump, path, section))[entry:entry + object_size]
    expected_bytes = b"".join(instructions)
    expected_relocations = []
    actual_relocations = relocs_at(path, entry, object_size, section, objdump)
    for index, (site, target) in reversed(tuple(enumerate(zip(sites, CALL_ORDER)))):
        if isa == "arm64" and platform == "windows":
            expected_relocations.append((site, "IMAGE_REL_ARM64_BRANCH26", target))
            expected_bytes = expected_bytes[:site] + bytes.fromhex("00000094") + expected_bytes[site + 4:]
        elif isa == "x86_64" and platform in ("macos", "windows") and actual_relocations:
            kind = "X86_64_RELOC_BRANCH" if platform == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocations.append((site + 1, kind, target))
            expected_bytes = expected_bytes[:site + 1] + bytes(4) + expected_bytes[site + 5:]
        elif isa == "riscv64":
            offset = site + 4 * index
            expected_relocations.extend(((offset, "R_RISCV_CALL_PLT", target), (offset, "R_RISCV_RELAX", "*ABS*")))
            expected_bytes = expected_bytes[:site] + bytes.fromhex("97000000e7800000") + expected_bytes[site + 4:]
    require(sorted(actual_relocations) == sorted(expected_relocations),
            f"{path}: unexpected G2 affine relocations")
    require(object_bytes == expected_bytes, f"{path}: object differs outside the checked relocations")


def image_source(models):
    source = ["namespace Crypto.BlsG2Affine"]
    for isa, prefix in PROFILES.items():
        instructions, sites, deltas, suffix = models[isa]
        source.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for (_, child), delta in zip(CHILDREN, deltas):
            source.append(f"def {prefix}{child}Delta : Int := {delta}")
        source.extend((f"def {prefix}Instructions : List (Array UInt8) := [",
                       ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]"
                                  for row in instructions),
                       "]"))
    suffix = ", ".join(f"0x{byte:02x}" for byte in models["riscv64"][3])
    return "\n".join(source + ["", f"def riscvReturnFetchSuffix : Array UInt8 := #[{suffix}]",
                               "", "end Crypto.BlsG2Affine", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    reports = {child: child.check(build, nm, root, objdump=objdump, lld=lld,
                                 lld_link=lld_link, ld64=ld64) for child, _ in CHILDREN}
    results, models = {}, {}
    with TemporaryDirectory(prefix="bls-g2-affine-linked-") as scratch:
        for target in reports[inverse]:
            platform, isa = target.removesuffix("-sha").split("-", 1)
            accelerated = target.endswith("-sha")
            profile = isa + ("-sha" if accelerated and isa == "x86_64" else "")
            folder = build / f"{platform}-{isa}"
            member_name = "bls12381x.o" if profile == "x86_64-sha" else MEMBER
            obj = folder / member_name
            archive = folder / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
            member, library = obj.read_bytes(), archive.read_bytes()
            export = ("_" if platform == "macos" else "") + EXPORTED
            index = BINDER.archive_binding(platform, library, member, export.encode(), member_name)
            probe = Path(scratch) / target
            relink(isa, platform, archive, probe, export, lld, lld_link, ld64)
            children = {child: report[target] for child, report in reports.items()}
            for child, receipt in children.items():
                require(receipt["archive_sha256"] == BINDER.sha256(library) and
                        receipt["object_sha256"] == BINDER.sha256(member),
                        f"{target}: {child.LEAF} certifies a different archive member")
            wrapper = inspect(probe, platform, isa, children, nm, objdump)
            require(models.setdefault(profile, wrapper) == wrapper,
                    f"{target}: different linked G2 affine code")
            instructions, sites, deltas, suffix = wrapper
            check_relocations(obj, platform, isa, instructions, sites, nm, objdump)
            receipt = {
                "archive_member_entry": index,
                "archive_sha256": BINDER.sha256(library),
                "object_sha256": BINDER.sha256(member),
                "relink_sha256": BINDER.sha256(probe.read_bytes()),
                "code_sha256": BINDER.sha256(b"".join(instructions)),
                "call_sites": sites,
                "callee_deltas": deltas,
                "return_fetch_suffix": suffix.hex(),
                **{child.LEAF: record for child, record in children.items()},
            }
            if platform != "macos":
                runner = folder / (("runner-sha" if accelerated else "runner") +
                                   (".exe" if platform == "windows" else ""))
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
