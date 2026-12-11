"""Bind the linked 64-byte Fp decoder, conversion constants, and scalar field callees."""
import argparse
import json
import re
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_add_standard_linked_images as add
import check_bls_fp_mul_linked_images as mul
import check_bls_fp_mul_standard_images as mul_standard
import check_bls_fp_sub_linked_images as sub
import check_bls_fp6_neg_linked_images as linked
from check_arm64_artifacts import require

BINDER = linked.BINDER
LEAF = "crypto_bls_fp_from_bytes64"
MODEL = "lean/Models/BlsFpFromBytes64Image.lean"
SIZES = {"arm64": 0xc8, "x86_64": 0xe2, "riscv64": 0x2de}
CALLEES = (mul_standard.LEAF, add.LEAF)
CALL_ORDER = (CALLEES[0], CALLEES[0], CALLEES[1])
R2_RECORD_OFFSET = 104
POOL_WORDS = (
    (0xF4DF1F341C341746, 0x0A76E6A609D104F1, 0x8DE5476C4C95B6D5,
     0x67EB88A9939D83C0, 0x9A793E85B519952D, 0x11988FE592CAE3AA),
    (0xED48AC6BD94CA1E0, 0x315F831E03A7ADF8, 0x9A53352A615E29DD,
     0x34C04E5E921E1761, 0x2512D43565724728, 0x0AA6346091755D4D),
)
POOLS = tuple(b"".join(word.to_bytes(8, "little") for word in words) for words in POOL_WORDS)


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


def pool_references(code, entry, isa):
    references = []
    site = 0
    for i, chunk in enumerate(code):
        word = int.from_bytes(chunk, "little")
        if isa == "arm64" and word & 0x9f00001f == 0x10000001:
            displacement = sub.signed(((word >> 29) & 3) + (4 * ((word >> 5) & 0x7ffff)), 21)
            adjustment = R2_RECORD_OFFSET if not references else 0
            if not references:
                require(int.from_bytes(code[i + 1], "little") == 0x9101a021, "missing AArch64 R² offset")
            references.append((site, entry + site + displacement + adjustment))
        elif isa == "x86_64" and len(chunk) == 7 and bytes(chunk[:3]) == bytes.fromhex("488d35"):
            references.append((site + 3, entry + site + 7 + int.from_bytes(chunk[3:], "little", signed=True)))
        elif isa == "riscv64" and len(chunk) == 4 and word & 0xfff == 0x597:
            low = int.from_bytes(code[i + 1], "little")
            require(low & 0xfffff == 0x58593, "missing RISC-V AUIPC low immediate")
            adjustment = R2_RECORD_OFFSET if not references else 0
            if not references:
                require(int.from_bytes(code[i + 2], "little") == 0x06858593, "missing RISC-V R² offset")
            references.append((site, entry + site + sub.signed(word & 0xfffff000, 32) +
                               sub.signed(low >> 20, 12) + adjustment))
        site += len(chunk)
    require(len(references) == len(POOLS), f"{isa}: unexpected Montgomery references")
    return references


def executable_bytes(path, os_name, isa, address, size):
    if os_name == "linux":
        return mul.elf_executable_bytes(path, address, size)
    reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
    return reader(path, isa, address, size, leaf="Montgomery conversion table")


def inspect(path, os_name, isa, parents, nm, objdump):
    entry, raw = linked.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = sub.chunks(path, entry, raw, isa, objdump)
    targets = {}
    for callee, binder, model in zip(CALLEES, (mul, add), parents):
        child_code, modulus_delta = model[isa]
        address, data = linked.region(os_name, path, isa, callee, sum(map(len, child_code)), nm)
        require(data == b"".join(child_code), f"{path}: {callee} differs from its checked image")
        pool = address + modulus_delta
        if os_name == "linux":
            binder.elf_constant(path, pool)
        else:
            reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
            binder.section_constant(reader, path, isa, pool)
        if isa == "riscv64":
            binder.elf_executable_bytes(path, address + len(data), 2)
        targets[callee] = address
    branches = calls(code, entry, isa)
    require([target for _, target in branches] == [targets[child] for child in CALL_ORDER],
            f"{path}: unexpected ordered scalar callees")
    if isa == "riscv64":
        sub.elf_executable_bytes(path, entry + SIZES[isa], 2)
    pools = pool_references(code, entry, isa)
    for (_, address), expected in zip(pools, POOLS):
        require(executable_bytes(path, os_name, isa, address, len(expected)) == expected,
                f"{path}: unexpected linked Montgomery conversion constant")
    return (code, [site for site, _ in branches], [targets[child] - entry for child in CALLEES],
            [address - entry for _, address in pools])


def object_provenance(obj, os_name, isa, code, sites, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    original_size = SIZES[isa] + (4 * len(CALL_ORDER) if isa == "riscv64" else 0)
    object_text = bytes(BINDER.object_text(objdump, obj, section))
    raw = object_text[entry:entry + original_size]
    require(len(raw) == original_size, f"{obj}: short wrapper object")
    relocations = sub.relocs_at(obj, entry, original_size, section, objdump)
    expected_relocs = []
    replacements = []
    for i, (site, callee) in enumerate(zip(sites, CALL_ORDER)):
        if isa == "arm64" and os_name == "windows":
            expected_relocs.append((site, "IMAGE_REL_ARM64_BRANCH26", callee))
            replacements.append((site, 4, bytes.fromhex("00000094")))
        elif isa == "x86_64" and os_name in ("macos", "windows"):
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocs.append((site + 1, kind, callee))
            replacements.append((site + 1, 4, bytes(4)))
        elif isa == "riscv64":
            loc = site + 4 * i
            expected_relocs.extend(((loc, "R_RISCV_CALL_PLT", callee), (loc, "R_RISCV_RELAX", "*ABS*")))
            replacements.append((site, 4, bytes.fromhex("97000000e7800000")))
    references = pool_references(code, 0, isa)
    if isa == "riscv64":
        symbols = {row.split()[-1]: int(row.split()[0], 16) for row in
                   subprocess.check_output([nm, "-an", obj], text=True).splitlines()
                   if re.match(r"^[0-9a-f]+ [a-zA-Z] ", row)}
        for index, ((site, _), pool) in enumerate(zip(references, POOLS)):
            at = site + 4 * sum(call < site for call in sites)
            pair = [(off, kind, symbol) for off, kind, symbol in relocations
                    if (off, kind) in ((at, "R_RISCV_PCREL_HI20"), (at + 4, "R_RISCV_PCREL_LO12_I"))]
            require(len(pair) == 2 and symbols[pair[1][2]] == entry + at, f"{obj}: invalid PC-relative pair")
            pool_at = symbols[pair[0][2]] + (R2_RECORD_OFFSET if index == 0 else 0)
            require(object_text[pool_at:pool_at + len(pool)] == pool, f"{obj}: wrong PC-relative table")
            expected_relocs.extend(pair)
            expected_relocs.extend((off, "R_RISCV_RELAX", "*ABS*") for off in (at, at + 4))
            replacements.append((site, 8, bytes.fromhex("9705000093850500")))
    elif isa == "x86_64" and os_name == "macos":
        symbol = "_" + mul.EXPORTED
        anchors = [row.split()[0] for row in subprocess.check_output([nm, "-n", obj], text=True).splitlines()
                   if row.split()[-2:] == ["T", symbol]]
        require(len(anchors) == 1, f"{obj}: missing Mach-O constant relocation anchor")
        anchor = int(anchors[0], 16)
        for (field, _), pool in zip(references, POOLS):
            addend = raw[field:field + 4]
            pool_at = anchor + int.from_bytes(addend, "little", signed=True)
            require(pool_at >= 0 and object_text[pool_at:pool_at + len(pool)] == pool,
                    f"{obj}: Mach-O relocation addend does not identify the conversion table")
            expected_relocs.append((field, "X86_64_RELOC_SIGNED", symbol))
            replacements.append((field, 4, addend))
    else:
        for (_, delta), pool in zip(references, POOLS):
            require(object_text[entry + delta:entry + delta + len(pool)] == pool, f"{obj}: wrong local table")
    expected = b"".join(code)
    for site, count, original in sorted(replacements, reverse=True):
        expected = expected[:site] + original + expected[site + count:]
    require(sorted(relocations) == sorted(expected_relocs), f"{obj}: unexpected wrapper relocations")
    require(raw == expected, f"{obj}: object differs outside approved relocation bytes")


def image_source(models, fast):
    source = ["namespace Crypto.BlsFpFromBytes64"]
    for name, model in (("arm64", models["arm64"]), ("x86", models["x86_64"]),
                        ("riscv", models["riscv64"]), ("x86ADX", fast["x86_64"])):
        code, sites, deltas, pools = model
        source.extend(["", f"def {name}CallOffsets : List Nat := {sites}",
                       f"def {name}MulDelta : Int := {deltas[0]}",
                       f"def {name}AddDelta : Int := {deltas[1]}",
                       f"def {name}RadixSquaredDelta : Int := {pools[0]}",
                       f"def {name}RadixCubedDelta : Int := {pools[1]}",
                       f"def {name}Instructions : List (Array UInt8) := ["])
        source.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "],"
                      for instruction in code[:-1])
        source.extend(("  #[" + ", ".join(f"0x{byte:02x}" for byte in code[-1]) + "]", "]"))
    return "\n".join(source + ["", "end Crypto.BlsFpFromBytes64", ""])


def verify(build, nm, objdump, lld, lld_link, ld64, accelerated=False):
    BINDER.CORE_OBJECTS = mul.CORE_OBJECTS
    mul.LEAF = mul_standard.LEAF
    mul.LAYOUT = mul_standard.LAYOUT
    mul_report, products = mul.verify(build, nm, objdump, lld, lld_link, ld64)
    if accelerated:
        mul.LAYOUT = {"x86_64": (62, 2099)}
        fast_report, fast_products = mul.verify(build, nm, objdump, lld, lld_link, ld64, accelerated=True)
        mul_report.update(fast_report)
        products.update(fast_products)
    pair = [(mul_report, products), add.verify(build, nm, objdump, lld, lld_link, ld64, accelerated)]
    parents = [model for _, model in pair]
    all_models = {}
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in SIZES:
            if accelerated and isa == 'riscv64':
                continue
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                directory = build / target
                member_name = "bls12381x.o" if accelerated and isa == "x86_64" else sub.MEMBER
                obj = directory / member_name
                archive = directory / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                member, archive_bytes = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + sub.EXPORTED
                if accelerated and isa == "arm64":
                    extracted = subprocess.check_output(["ar", "p", str(archive), member_name])
                else:
                    extracted = mul.accelerated_object(archive_bytes, member_name) if accelerated else BINDER.archive_object(archive_bytes, member_name)
                require(extracted == member, f"{target}: archive differs")
                index = BINDER.archive_binding(os_name, archive_bytes, member, export.encode(), member_name)
                probe = Path(scratch) / target
                linked.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                code, sites, deltas, pools = inspect(probe, os_name, isa, parents, nm, objdump)
                require(all_models.setdefault(isa, (code, sites, deltas, pools)) == (code, sites, deltas, pools),
                        f"{target}: different linked wrapper")
                object_provenance(obj, os_name, isa, code, sites, nm, objdump)
                runner_digest = {}
                if os_name != "macos":
                    suffix = "-sha" if accelerated else ""
                    extension = ".exe" if os_name == "windows" else ""
                    runner = directory / f"runner{suffix}{extension}"
                    require(inspect(runner, os_name, isa, parents, nm, objdump) == (code, sites, deltas, pools),
                            f"{target}: runner differs")
                    runner_digest = {"runner_sha256": BINDER.sha256(runner.read_bytes())}
                report[target] = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites,
                    "callee_deltas": deltas,
                    "constant_deltas": pools,
                    "fp_mul": pair[0][0][target],
                    "fp_add": pair[1][0][target],
                    **runner_digest,
                }
    return report, all_models, parents


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    mul_standard.check(build, nm, root)
    report, models, _ = verify(build, nm, objdump, lld, lld_link, ld64)
    accelerated, fast, _ = verify(build, nm, objdump, lld, lld_link, ld64, accelerated=True)
    require(models["arm64"] == fast["arm64"], "ARM accelerated 64-byte decoder differs")
    require((root / MODEL).read_text() == image_source(models, fast), "Fp 64-byte decoder linked model differs")
    report.update({target + "-sha": binding for target, binding in accelerated.items()})
    add.check_all_profiles(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    require(len(report) == 13, "expected all 13 profiles")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, model, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        accelerated, fast, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld", accelerated=True)
        require(model["arm64"] == fast["arm64"], "ARM accelerated 64-byte decoder differs")
        args.generate.write_text(image_source(model, fast))
        report.update({target + "-sha": binding for target, binding in accelerated.items()})
    else:
        report = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(report, indent=2, sort_keys=True))
