"""Bind the linked G1 affine wrapper and its field calls on each target."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_inverse_linked_images as inverse
import check_bls_fp_inverse_standard_linked_images as checked_inverse
from check_bls_fp_mul_standard_images import LEAF as PRODUCT
from generate_riscv64_sail_decode import instruction_chunks
from check_arm64_artifacts import require
from check_bls_fp_inverse_linked_images import BINDER, ROOT, calls, chunks, region, relink
from check_bls_fp_sub_linked_images import EXPORTED, MEMBER, elf_executable_bytes, relocs_at

ENTRY = "crypto_bls_g1_affine"
MODEL = Path("lean/Models/BlsG1AffineImage.lean")
SIZES = inverse.CALLERS[ENTRY]
PROFILES = {"arm64": "arm64", "x86_64": "x86", "x86_64-sha": "x86ADX", "riscv64": "riscv"}
CALL_ORDER = (inverse.LEAF,) + (PRODUCT,) * 4


def inspect(path, platform, isa, profile, inverse_report, product, nm, objdump):
    entry, raw = region(platform, path, isa, ENTRY, SIZES[isa], nm)
    instructions = chunks(path, entry, raw, isa, objdump)
    child_size = inverse.SIZES[isa]
    inverse_pc, inverse_bytes = region(platform, path, isa, inverse.LEAF, child_size, nm)
    product_bytes = b"".join(product)
    product_pc, linked_product = region(platform, path, isa, PRODUCT, len(product_bytes), nm)
    require(BINDER.sha256(inverse_bytes) == inverse_report["code_sha256"],
            f"{path}: inverse differs from its checked profile")
    require(linked_product == product_bytes,
            f"{path}: field multiplication differs from its checked profile")
    _, call, delta, site, literal = checked_inverse.inspect(
        path, platform, isa, inverse_report["fp_pow"], product,
        {"arm64": 1824, "x86_64": 2208, "x86_64-sha": 2104, "riscv64": 2480}[profile], nm, objdump)
    require((call, delta, site, literal) == (
        inverse_report["call_site"], inverse_report["callee_delta"],
        inverse_report["exponent_site"], inverse_report["exponent_delta"]),
        f"{path}: inverse call or literal differs from its checked profile")
    require(inverse_pc + delta + inverse_report["fp_pow"]["callee_delta"] == product_pc,
            f"{path}: direct and transitive field multiplication targets differ")
    edges = calls(instructions, entry, isa)
    require([destination for _, destination in edges] == [inverse_pc] + [product_pc] * 4,
            f"{path}: unexpected G1 affine call targets")
    if isa == "riscv64":
        elf_executable_bytes(path, entry + len(raw), 2)
    return instructions, [offset for offset, _ in edges], [inverse_pc - entry, product_pc - entry]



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
            f"{path}: unexpected G1 affine relocations")
    require(object_bytes == expected_bytes, f"{path}: object differs outside the checked relocations")


def image_source(models):
    source = ["namespace Crypto.BlsG1Affine"]
    for profile, prefix in PROFILES.items():
        instructions, sites, deltas = models[profile]
        source.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for child, delta in zip(("Inverse", "Multiply"), deltas):
            source.append(f"def {prefix}{child}Delta : Int := {delta}")
        source.extend((f"def {prefix}Instructions : List (Array UInt8) := [",
                       ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]"
                                  for row in instructions),
                       "]"))
    return "\n".join(source + ["", "end Crypto.BlsG1Affine", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    children = checked_inverse.check(build, nm, root)
    products = {
        name: instruction_chunks("BlsFpMulStandard", prefix + "Instructions", has_namespace=False)
        for name, prefix in PROFILES.items()
    }
    results, models = {}, {}
    with TemporaryDirectory(prefix="bls-g1-affine-linked-") as scratch:
        for target, child in children.items():
            platform, isa = target.removesuffix("-sha").split("-", 1)
            fast = target.endswith("-sha")
            profile = target.removeprefix(platform + "-") if isa == "x86_64" else isa
            folder = build / f"{platform}-{isa}"
            member_name = "bls12381x.o" if profile == "x86_64-sha" else MEMBER
            obj = folder / member_name
            archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
            member, library = obj.read_bytes(), archive.read_bytes()
            export = ("_" if platform == "macos" else "") + EXPORTED
            require(BINDER.sha256(library) == child["archive_sha256"]
                    and BINDER.sha256(member) == child["object_sha256"],
                    f"{target}: inverse binding describes a different archive member")
            index = child["archive_member_entry"]
            probe = Path(scratch) / target
            relink(isa, platform, archive, probe, export, lld, lld_link, ld64)
            product = products[profile]
            wrapper = inspect(probe, platform, isa, profile, child, product, nm, objdump)
            require(models.setdefault(profile, wrapper) == wrapper, f"{target}: different linked G1 affine code")
            instructions, sites, deltas = wrapper
            check_relocations(obj, platform, isa, instructions, sites, nm, objdump)
            receipt = {
                "archive_member_entry": index,
                "archive_sha256": BINDER.sha256(library),
                "object_sha256": BINDER.sha256(member),
                "relink_sha256": BINDER.sha256(probe.read_bytes()),
                "code_sha256": BINDER.sha256(b"".join(instructions)),
                "call_sites": sites,
                "callee_deltas": deltas,
                "fp_inverse": child,
            }
            if platform != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, profile, child, product, nm, objdump) == wrapper,
                        f"{target}: runner differs from the checked code")
                receipt["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            results[target] = receipt
    require(models["x86_64"] == models["x86_64-sha"],
            "x86 baseline and BMI2/ADX must use the identical affine wrapper")
    source = image_source(models)
    if generate is None:
        require((root / MODEL).read_text() == source, "G1 affine model differs from the linked targets")
    else:
        generate.write_text(source)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
