"""Bind the linked G2 compression wrapper and its callees on each target."""
import argparse
import json
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g2_affine_linked_images as affine
import check_bls_fp_to_bytes_standard_images as encode
import check_bls_fp2_sign_bit_standard_images as sign
from check_arm64_artifacts import require
from check_bls_fp_inverse_linked_images import BINDER, ROOT, calls, chunks, region, relink
from check_bls_fp_sub_linked_images import MEMBER, elf_executable_bytes, relocs_at
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_hmac_linked_images import read_images

ENTRY = "crypto_bls_g2_compress"
MODEL = Path("lean/Models/BlsG2CompressImage.lean")
SIZES = {"arm64": 0xEC, "x86_64": 0xE7, "riscv64": 0x98}
CHILDREN = (
    (affine, "Affine", affine.SIZES, affine.ENTRY),
    (encode, "ToBytes", encode.SIZES, encode.LEAF),
    (sign, "SignBit", sign.SIZES, sign.LEAF),
)
PROFILES = affine.PROFILES
CALL_ORDER = (affine.ENTRY, encode.LEAF, encode.LEAF, sign.LEAF)


def entry_region(path, platform, isa, nm):
    size = SIZES[isa]
    if platform == "linux":
        machine = {"arm64": 183, "x86_64": 62, "riscv64": 243}[isa]
        entry, code = read_images(path, nm, machine, 0, 0, {ENTRY: (ENTRY, "T")})[ENTRY]
        require(len(code) == size, f"{path}: wrong compression code extent")
        return entry, code
    if platform == "macos":
        return symbol_bytes_macho(path, isa, size, nm, "_" + ENTRY, symbol_kind="T")
    machine = {"arm64": 0xAA64, "x86_64": 0x8664}[isa]
    return symbol_bytes_pe(path, machine, size, nm, ENTRY, symbol_kind="T")


def object_entry(path, nm):
    matches = []
    for row in subprocess.check_output([nm, "-n", path], text=True).splitlines():
        fields = row.split()
        if len(fields) == 3 and fields[2].removeprefix("_") == ENTRY:
            require(fields[1] == "T", f"{path}: compression entry is not exported")
            matches.append(int(fields[0], 16))
    require(len(matches) == 1, f"{path}: expected one compression entry")
    return matches[0]


def inspect(path, platform, isa, child_reports, nm, objdump):
    entry, raw = entry_region(path, platform, isa, nm)
    instructions = chunks(path, entry, raw, isa, objdump)
    destinations = {}
    for child, _, sizes, name in CHILDREN:
        address, code = region(platform, path, isa, name, sizes[isa], nm)
        require(BINDER.sha256(code) == child_reports[child]["code_sha256"],
                f"{path}: {name} differs from the checked implementation")
        destinations[name] = address
    edges = calls(instructions, entry, isa)
    require([destination for _, destination in edges] == [destinations[name] for name in CALL_ORDER],
            f"{path}: unexpected G2 compression call targets")
    suffix = elf_executable_bytes(path, entry + len(raw), 2) if isa == "riscv64" else b""
    return instructions, [offset for offset, _ in edges], [
        destinations[name] - entry for _, _, _, name in CHILDREN], suffix


def check_relocations(path, platform, isa, instructions, sites, nm, objdump):
    section = "__text" if platform == "macos" else ".text"
    entry = object_entry(path, nm)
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
            f"{path}: unexpected G2 compression relocations")
    require(object_bytes == expected_bytes, f"{path}: object differs outside the checked relocations")


def image_source(models):
    source = ["namespace Crypto.BlsG2Compress"]
    for profile, prefix in PROFILES.items():
        instructions, sites, deltas, _ = models[profile]
        source.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for (_, child, _, _), delta in zip(CHILDREN, deltas):
            source.append(f"def {prefix}{child}Delta : Int := {delta}")
        source.extend((f"def {prefix}Instructions : List (Array UInt8) := [",
                       ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]"
                                  for row in instructions),
                       "]"))
    suffix = ", ".join(f"0x{byte:02x}" for byte in models["riscv64"][3])
    return "\n".join(source + ["", f"def riscvReturnFetchSuffix : Array UInt8 := #[{suffix}]",
                               "", "end Crypto.BlsG2Compress", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    reports = {child: child.check(build, nm, root, objdump=objdump, lld=lld,
                                 lld_link=lld_link, ld64=ld64) for child, _, _, _ in CHILDREN}
    results, models = {}, {}
    with TemporaryDirectory(prefix="bls-g2-compress-linked-") as scratch:
        require(all(set(report) == set(reports[affine]) for report in reports.values()),
                "G2 compression child profile sets differ")
        for target in reports[affine]:
            baseline = target.removesuffix("-sha")
            platform, isa = baseline.split("-", 1)
            accelerated = target != baseline
            profile = "x86_64-sha" if accelerated and isa == "x86_64" else isa
            folder = build / baseline
            member_name = "bls12381x.o" if profile == "x86_64-sha" else MEMBER
            obj = folder / member_name
            archive = folder / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
            member, library = obj.read_bytes(), archive.read_bytes()
            export = ("_" if platform == "macos" else "") + ENTRY
            index = BINDER.archive_binding(platform, library, member, export.encode(), member_name)
            probe = Path(scratch) / target
            relink(isa, platform, archive, probe, export, lld, lld_link, ld64)
            children = {child: report[target] for child, report in reports.items()}
            for child, _, _, name in CHILDREN:
                evidence = children[child]
                require(evidence["archive_sha256"] == BINDER.sha256(library)
                        and evidence["object_sha256"] == BINDER.sha256(member),
                        f"{target}: {name} certifies a different archive member")
            wrapper = inspect(probe, platform, isa, children, nm, objdump)
            require(models.setdefault(profile, wrapper) == wrapper,
                    f"{target}: different linked G2 compression code")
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
                **{name: children[child] for child, _, _, name in CHILDREN},
            }
            if platform != "macos":
                runner = folder / (("runner-sha" if accelerated else "runner") +
                                   (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, children, nm, objdump) == wrapper,
                        f"{target}: runner differs from the checked code")
                require(all(evidence["runner_sha256"] == BINDER.sha256(runner.read_bytes())
                            for evidence in children.values()),
                        f"{target}: child receipts bind different runners")
                receipt["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            results[target] = receipt
    source = image_source(models)
    if generate is None:
        require((root / MODEL).read_text() == source, "G2 compression model differs from the linked targets")
    else:
        generate.write_text(source)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
