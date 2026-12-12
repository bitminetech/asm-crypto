"""Bind the linked Fp2 nonresidue multiply and its Fp subtraction and addition."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_add_linked_images as add
import check_bls_fp_sub_linked_images as sub
import check_bls_fp6_neg_linked_images as linked
from check_arm64_artifacts import require

BINDER = linked.BINDER
LEAF = "crypto_bls_fp2_mul_nr_compat"
MODEL = "lean/Models/BlsFp2MulNrImage.lean"
SIZES = {"arm64": 136, "x86_64": 160, "riscv64": 112}
CALLEES = (sub, add)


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


def inspect(path, os_name, isa, parents, nm, objdump):
    entry, raw = linked.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = sub.chunks(path, entry, raw, isa, objdump)
    targets = []
    for binder, model in zip(CALLEES, parents):
        child_code, modulus_delta = model[isa]
        address, data = linked.region(os_name, path, isa, binder.LEAF, binder.LAYOUT[isa][1], nm)
        require(data == b"".join(child_code), f"{path}: {binder.LEAF} differs from its checked image")
        pool = address + modulus_delta
        if os_name == "linux":
            binder.elf_constant(path, pool)
        else:
            reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
            binder.section_constant(reader, path, isa, pool)
        if isa == "riscv64":
            binder.elf_executable_bytes(path, address + len(data), 2)
        targets.append(address)
    branches = calls(code, entry, isa)
    require([target for _, target in branches] == targets, f"{path}: expected native calls to Fp sub and add")
    if isa == "riscv64":
        sub.elf_executable_bytes(path, entry + SIZES[isa], 2)
    return code, [site for site, _ in branches], [target - entry for target in targets]


def object_provenance(obj, os_name, isa, code, sites, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    original_size = SIZES[isa] + (8 if isa == "riscv64" else 0)
    raw = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + original_size]
    require(len(raw) == original_size, f"{obj}: short wrapper object")
    relocations = sub.relocs_at(obj, entry, original_size, section, objdump)
    expected_relocs = []
    expected = b"".join(code)
    for i, (site, callee) in reversed(tuple(enumerate(zip(sites, CALLEES)))):
        if isa == "arm64" and os_name == "windows":
            expected_relocs.append((site, "IMAGE_REL_ARM64_BRANCH26", callee.LEAF))
            expected = expected[:site] + bytes.fromhex("00000094") + expected[site + 4:]
        elif isa == "x86_64" and os_name in ("macos", "windows"):
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocs.append((site + 1, kind, callee.LEAF))
            expected = expected[:site + 1] + bytes(4) + expected[site + 5:]
        elif isa == "riscv64":
            loc = site + 4 * i
            expected_relocs.extend(((loc, "R_RISCV_CALL_PLT", callee.LEAF), (loc, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:site] + bytes.fromhex("97000000e7800000") + expected[site + 4:]
    require(sorted(relocations) == sorted(expected_relocs), f"{obj}: unexpected call relocation")
    require(raw == expected, f"{obj}: object differs outside approved relocation bytes")


def image_source(models):
    source = ["namespace Crypto.BlsFp2MulNr"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, deltas = models[isa]
        source.extend(["", f"def {name}SubCallOffset : Nat := {sites[0]}",
                       f"def {name}AddCallOffset : Nat := {sites[1]}",
                       f"def {name}SubDelta : Int := {deltas[0]}",
                       f"def {name}AddDelta : Int := {deltas[1]}",
                       f"def {name}Instructions : List (Array UInt8) := ["])
        source.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "],"
                      for instruction in code[:-1])
        source.extend(("  #[" + ", ".join(f"0x{byte:02x}" for byte in code[-1]) + "]", "]"))
    return "\n".join(source + ["", "end Crypto.BlsFp2MulNr", ""])


def verify(build, nm, objdump, lld, lld_link, ld64):
    pair = [callee.verify(build, nm, objdump, lld, lld_link, ld64) for callee in CALLEES]
    parents = [model for _, model in pair]
    all_models = {}
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in SIZES:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                directory = build / target
                obj, archive = directory / sub.MEMBER, directory / "libasm-crypto.a"
                member, archive_bytes = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + sub.EXPORTED
                require(BINDER.archive_object(archive_bytes, sub.MEMBER) == member, f"{target}: archive differs")
                index = BINDER.archive_binding(os_name, archive_bytes, member, export.encode(), sub.MEMBER)
                probe = Path(scratch) / target
                linked.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                code, sites, deltas = inspect(probe, os_name, isa, parents, nm, objdump)
                require(all_models.setdefault(isa, (code, sites, deltas)) == (code, sites, deltas),
                        f"{target}: different linked wrapper")
                object_provenance(obj, os_name, isa, code, sites, nm, objdump)
                runner_digest = {}
                if os_name != "macos":
                    runner = directory / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(runner, os_name, isa, parents, nm, objdump) == (code, sites, deltas),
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
                    "fp_sub": pair[0][0][target],
                    "fp_add": pair[1][0][target],
                    **runner_digest,
                }
    return report, all_models, parents


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    report, models, parents = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / MODEL).read_text() == image_source(models), "Fp2 nonresidue linked model differs")
    for callee, parent in zip(CALLEES, parents):
        require((root / callee.IMAGE).read_text() == callee.image_source(parent), f"{callee.LEAF} model differs")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, model, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        args.generate.write_text(image_source(model))
    else:
        report = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(report, indent=2, sort_keys=True))
