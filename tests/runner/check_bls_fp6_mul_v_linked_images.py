"""Bind the Fp6 rotation to its exact linked Fp2 nonresidue multiplier."""
import argparse
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_mul_nr_linked_images as fp2
import check_bls_fp6_neg_linked_images as linked
from check_arm64_artifacts import require

ROOT = Path(__file__).resolve().parents[2]
BINDER = linked.BINDER
LEAF = "crypto_bls_fp6_mul_v"
MODEL = "lean/Models/BlsFp6MulVImage.lean"
SIZES = {"arm64": 252, "x86_64": 581, "riscv64": 150}


def inspect(path, os_name, isa, wrapper, children, nm, objdump):
    entry, raw = linked.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = fp2.sub.chunks(path, entry, raw, isa, objdump)
    target = fp2.inspect(path, os_name, isa, children, nm, objdump)
    require(target == wrapper, f"{path}: Fp2 callee differs from its checked bytes")
    callee, _ = linked.region(os_name, path, isa, fp2.LEAF, fp2.SIZES[isa], nm)
    branches = fp2.calls(code, entry, isa)
    require(len(branches) == 1 and branches[0][1] == callee, f"{path}: invalid Fp2 nonresidue call")
    if isa == "riscv64":
        fp2.sub.elf_executable_bytes(path, entry + SIZES[isa], 2)
    return code, branches[0][0], callee - entry


def object_provenance(obj, os_name, isa, code, site, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    size = SIZES[isa] + (4 if isa == "riscv64" else 0)
    raw = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + size]
    expected = b"".join(code)
    relocs = []
    if isa == "arm64" and os_name == "windows":
        expected = expected[:site] + bytes.fromhex("00000094") + expected[site + 4:]
        relocs = [(site, "IMAGE_REL_ARM64_BRANCH26", fp2.LEAF)]
    elif isa == "x86_64" and os_name in ("macos", "windows"):
        kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
        expected = expected[:site + 1] + bytes(4) + expected[site + 5:]
        relocs = [(site + 1, kind, fp2.LEAF)]
    elif isa == "riscv64":
        expected = expected[:site] + bytes.fromhex("97000000e7800000") + expected[site + 4:]
        relocs = [(site, "R_RISCV_CALL_PLT", fp2.LEAF), (site, "R_RISCV_RELAX", "*ABS*")]
    require(sorted(fp2.sub.relocs_at(obj, entry, size, section, objdump)) == sorted(relocs),
            f"{obj}: invalid call relocations")
    require(raw == expected, f"{obj}: unexpected object bytes outside the call relocation")


def image_source(models):
    lines = ["namespace Crypto.BlsFp6MulV"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, site, delta = models[isa]
        lines.extend(["", f"def {name}CallOffset : Nat := {site}",
                      f"def {name}CalleeDelta : Int := {delta}",
                      f"def {name}Instructions : List (Array UInt8) := ["])
        chunks = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "]"
                  for instruction in code]
        lines.extend([",\n".join(chunks), "]"])
    return "\n".join(lines + ["", "end Crypto.BlsFp6MulV", ""])


def verify(build, nm, objdump, lld, lld_link, ld64):
    nested, wrappers, children = fp2.verify(build, nm, objdump, lld, lld_link, ld64)
    all_models = {}
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in SIZES:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                directory = build / target
                obj, archive = directory / fp2.sub.MEMBER, directory / "libasm-crypto.a"
                member, archive_bytes = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + fp2.sub.EXPORTED
                index = BINDER.archive_binding(os_name, archive_bytes, member, export.encode(), fp2.sub.MEMBER)
                probe = Path(scratch) / target
                linked.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                code, site, delta = inspect(probe, os_name, isa, wrappers[isa], children, nm, objdump)
                model = (code, site, delta)
                require(all_models.setdefault(isa, model) == model, f"{target}: different linked wrapper")
                object_provenance(obj, os_name, isa, code, site, nm, objdump)
                runner_digest = {}
                if os_name != "macos":
                    runner = directory / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(runner, os_name, isa, wrappers[isa], children, nm, objdump) == model,
                            f"{target}: runner differs from relinked wrapper")
                    runner_digest = {"runner_sha256": BINDER.sha256(runner.read_bytes())}
                report[target] = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_site": site,
                    "callee_delta": delta,
                    "fp2_mul_nr": nested[target],
                    **runner_digest,
                }
    return report, all_models, wrappers, children


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    report, models, wrappers, children = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / MODEL).read_text() == image_source(models), "Fp6 mul-v model differs")
    require((root / fp2.MODEL).read_text() == fp2.image_source(wrappers), "Fp2 nonresidue model differs")
    for callee, child in zip(fp2.CALLEES, children):
        require((root / callee.IMAGE).read_text() == callee.image_source(child), f"{callee.LEAF} model differs")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, model, _, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        args.generate.write_text(image_source(model))
    else:
        report = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(report, indent=2, sort_keys=True))
