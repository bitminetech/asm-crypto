#!/usr/bin/env python3
"""Bind each BLS key validation wrapper to the two already checked linked callees."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp12_cyclotomic_square_linked_images import calls
from check_bls_fp_add_standard_linked_images import chunks, elf_executable_bytes

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/BlsKeyValidatePointImage.lean")
LEAF = "crypto_bls_key_validate_point"
ENTRY_EXPORT = "crypto_bls_key_validate"
CHILDREN = ("crypto_bls_g1_uncompress", "crypto_bls_g1_in_subgroup")
SIZES = {"arm64": 0x114, "riscv64": 0xaa, "x86_64": 0x1b5}
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}


def inspect(path, platform, isa, nm, objdump):
    size = SIZES[isa]
    entry, raw = region(platform, path, isa, LEAF, size, nm)
    suffix = elf_executable_bytes(path, entry + size, 2) if isa == "riscv64" else b""
    code = chunks(path, entry, raw, isa, objdump)
    child_entries = [BINDER.symbol(path, nm, leaf=name, elf=platform == "linux")[0]
                     for name in CHILDREN]
    decoded_calls = calls(code, entry, isa)
    require([target for _, target in decoded_calls] == child_entries,
            f"{path}: unexpected BLS key validation call targets")
    return code, [site for site, _ in decoded_calls], [target - entry for target in child_entries], suffix


def image_source(images):
    namespace = "Crypto.BlsKeyValidatePoint.Image"
    lines = [f"namespace {namespace}"]
    for profile, tag in TAGS.items():
        code, sites, deltas, suffix = images[profile]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for name, delta in zip(("Uncompress", "Subgroup"), deltas):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]," for insn in code)
        lines.append("]")
        if suffix:
            lines.append(f"def {tag}FetchSuffix : Array UInt8 := #[" +
                         ", ".join(f"0x{byte:02x}" for byte in suffix) + "]")
    return "\n".join([*lines, "", f"end {namespace}", ""])


def check(build, nm, root, *, generate=False):
    def child(name):
        script = root / "tests" / "runner" / f"check_bls_g1_{name}_linked_images.py"
        return json.loads(subprocess.check_output([sys.executable, "-I", str(script), "--build", str(build)]))

    uncompress, subgroup = child("uncompress"), child("in_subgroup")
    require(len(uncompress) == 13 and uncompress.keys() == subgroup.keys(),
            "the linked callees must cover the same thirteen profiles")
    images, report = {}, {}
    with TemporaryDirectory(prefix="bls-key-validate-point-linked-") as scratch:
        for profile, parser in uncompress.items():
            platform, isa = profile.removesuffix("-sha").split("-")
            fast = profile.endswith("-sha")
            folder = build / f"{platform}-{isa}"
            archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
            member_name = "bls12381x.o" if isa == "x86_64" and fast else "bls12381.o"
            export = ("_" if platform == "macos" else "") + ENTRY_EXPORT
            member = (folder / member_name).read_bytes()
            library = archive.read_bytes()
            require(subprocess.check_output(["llvm-ar", "p", str(archive), member_name]) == member,
                    f"{profile}: the archive contains a different object")
            index = BINDER.archive_binding(platform, library, member, export.encode(), member_name)
            archive_hash = BINDER.sha256(library)
            member_hash = BINDER.sha256(member)
            predicate = subgroup[profile]
            for callee in (parser, predicate):
                require(callee["archive_sha256"] == archive_hash and callee["object_sha256"] == member_hash,
                        f"{profile}: linked caller and callee select different objects")
            probe = Path(scratch) / profile
            relink(isa, platform, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
            image = inspect(probe, platform, isa, nm, "llvm-objdump")
            model = isa + ("-adx" if isa == "x86_64" and fast else "")
            require(images.setdefault(model, image) == image, f"{profile}: key validation wrapper image differs")
            code, sites, deltas, suffix = image
            row = {"archive_sha256": archive_hash, "object_sha256": member_hash,
                   "archive_member_offset": index, "relink_sha256": BINDER.sha256(probe.read_bytes()),
                   "wrapper_sha256": BINDER.sha256(b"".join(code)),
                   "fetch_suffix_hex": suffix.hex(), "call_sites": sites, "callee_deltas": deltas,
                   "children": {"g1_uncompress": parser, "g1_in_subgroup": predicate}}
            if platform != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, nm, "llvm-objdump") == image,
                        f"{profile}: runner key validation image differs")
                row["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            report[profile] = row
    source = image_source(images)
    if generate:
        (root / MODEL).write_text(source)
    else:
        require((root / MODEL).read_text() == source, "key validation profile differs from the Lean image")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
