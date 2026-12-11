"""Bind the linked G1 compression wrapper and its callees on each target."""
import argparse
import json
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g1_affine_linked_images as affine
import check_bls_fp_canonical_standard_images as canonical
import check_bls_fp_mul_standard_images as multiply
import check_bls_fp_to_bytes_standard_images as encode
import check_bls_fp_sign_bit_standard_images as sign
from check_arm64_artifacts import require
from check_bls_fp_inverse_linked_images import BINDER, ROOT, calls, chunks, region, relink
from check_bls_fp_sub_linked_images import EXPORTED, MEMBER, elf_executable_bytes, relocs_at
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_hmac_linked_images import read_images
from generate_riscv64_sail_decode import instruction_chunks

ENTRY = "crypto_bls_g1_compress"
MODEL = Path("lean/Models/BlsG1CompressImage.lean")
SIZES = {"arm64": 0xBC, "x86_64": 0xA0, "riscv64": 0x8E}
CHILDREN = (
    (affine, "Affine", affine.SIZES, affine.ENTRY),
    (encode, "ToBytes", encode.SIZES, encode.LEAF),
    (sign, "SignBit", sign.SIZES, sign.LEAF),
)
CALL_ORDER = tuple(name for _, _, _, name in CHILDREN)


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


def match_field_children(path, platform, isa, profile, children, nm, objdump):
    prefix = affine.PROFILES[profile]
    product = b"".join(instruction_chunks("BlsFpMulStandard", prefix + "Instructions", has_namespace=False))
    product_pc, actual = region(platform, path, isa, multiply.LEAF, len(product), nm)
    require(actual == product, f"{path}: field multiplication differs from the checked profile")
    canonical_pc, raw = region(platform, path, isa, canonical.LEAF, canonical.SIZES[isa], nm)
    canonical_report = children[encode]["fp_canonical"]

    def check_call(address, binary, receipt):
        require(BINDER.sha256(binary) == receipt["code_sha256"], f"{path}: callee code differs")
        edges = calls(chunks(path, address, binary, isa, objdump), address, isa)
        require(edges == [(receipt["call_offset"], address + receipt["callee_delta"])],
                f"{path}: unexpected callee dispatch")
        if isa == "riscv64":
            elf_executable_bytes(path, address + len(binary), 2)
        return edges[0][1]

    require(check_call(canonical_pc, raw, canonical_report) == product_pc,
            f"{path}: canonicalization must call the checked product")
    modulus_offset = {"arm64": 1824, "x86_64": 2208, "x86_64-sha": 2104, "riscv64": 2480}[profile]

    def check_constant(address):
        if platform == "linux":
            multiply.binder.elf_constant(path, address)
        else:
            reader = BINDER.macho_code_at if platform == "macos" else BINDER.pe_code_at
            multiply.binder.section_constant(reader, path, isa, address)

    check_constant(product_pc + modulus_offset)
    for child in (encode, sign):
        address, raw = region(platform, path, isa, child.LEAF, child.SIZES[isa], nm)
        report = children[child]
        require(report["fp_canonical"] == canonical_report, f"{path}: different checked canonicalization profile")
        require(check_call(address, raw, report) == canonical_pc, f"{path}: unexpected canonicalization target")
        if child is sign:
            check_constant(address + report["modulus_delta"])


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
            f"{path}: unexpected G1 compression call targets")
    if isa == "riscv64":
        elf_executable_bytes(path, entry + len(raw), 2)
    return instructions, [offset for offset, _ in edges], [
        destinations[name] - entry for name in CALL_ORDER]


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
            f"{path}: unexpected G1 compression relocations")
    require(object_bytes == expected_bytes, f"{path}: object differs outside the checked relocations")


def image_source(models):
    source = ["namespace Crypto.BlsG1Compress"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        instructions, sites, deltas = models[isa]
        source.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for (_, child, _, _), delta in zip(CHILDREN, deltas):
            source.append(f"def {prefix}{child}Delta : Int := {delta}")
        source.extend((f"def {prefix}Instructions : List (Array UInt8) := [",
                       ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]"
                                  for row in instructions),
                       "]"))
    return "\n".join(source + ["", "end Crypto.BlsG1Compress", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    reports = {child: child.check(build, nm, root, objdump=objdump, lld=lld,
                                 lld_link=lld_link, ld64=ld64) for child, _, _, _ in CHILDREN}
    results, models = {}, {}
    with TemporaryDirectory(prefix="bls-g1-compress-linked-") as scratch:
        for target in reports[affine]:
            platform, isa = target.removesuffix("-sha").split("-", 1)
            accelerated = target.endswith("-sha")
            profile = "x86_64-sha" if accelerated and isa == "x86_64" else isa
            folder = build / f"{platform}-{isa}"
            member_name = "bls12381x.o" if profile == "x86_64-sha" else MEMBER
            obj = folder / member_name
            archive = folder / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
            member, library = obj.read_bytes(), archive.read_bytes()
            archive_sha = BINDER.sha256(library)
            object_sha = BINDER.sha256(member)
            children = {child: report[target] for child, report in reports.items()}
            for child, report in children.items():
                require((archive_sha, object_sha) == (report["archive_sha256"], report["object_sha256"]),
                        f"{target}: {child.__name__} describes a different archive member")
            export = ("_" if platform == "macos" else "") + EXPORTED
            index = BINDER.archive_binding(platform, library, member, export.encode(), member_name)
            probe = Path(scratch) / target
            relink(isa, platform, archive, probe, export, lld, lld_link, ld64)
            require(BINDER.sha256(probe.read_bytes()) == children[affine]["relink_sha256"],
                    f"{target}: affine was checked in a different probe")
            match_field_children(probe, platform, isa, profile, children, nm, objdump)
            wrapper = inspect(probe, platform, isa, children, nm, objdump)
            require(models.setdefault(profile, wrapper) == wrapper, f"{target}: different linked G1 compression code")
            instructions, sites, deltas = wrapper
            check_relocations(obj, platform, isa, instructions, sites, nm, objdump)
            receipt = {
                "archive_member_entry": index,
                "archive_sha256": archive_sha,
                "object_sha256": object_sha,
                "relink_sha256": BINDER.sha256(probe.read_bytes()),
                "code_sha256": BINDER.sha256(b"".join(instructions)),
                "call_sites": sites,
                "callee_deltas": deltas,
                "callees": {name: children[child] for child, _, _, name in CHILDREN},
            }
            if platform != "macos":
                runner = folder / (("runner-sha" if accelerated else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, children, nm, objdump) == wrapper,
                        f"{target}: runner differs from the checked code")
                receipt["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                require(all(receipt["runner_sha256"] == child["runner_sha256"] for child in children.values()),
                        f"{target}: callees were checked against different runner bytes")
            results[target] = receipt
    require(len(results) == 13, "expected all 13 profiles")
    require(models["x86_64"] == models["x86_64-sha"],
            "x86 baseline and BMI2/ADX must use the identical compression wrapper")
    source = image_source(models)
    if generate is None:
        require((root / MODEL).read_text() == source, "G1 compression model differs from the linked targets")
    else:
        generate.write_text(source)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
