#!/usr/bin/env python3
"""Bind each BLS key validation wrapper to the checked linked point-validation callee."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_bls_fp12_cyclotomic_square_linked_images import calls
from check_bls_fp_add_standard_linked_images import chunks, elf_executable_bytes
from check_kzg_fr_inverse_linked_images import code_at

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/BlsKeyValidateImage.lean")
LEAF = "crypto_bls_key_validate"
ENTRY_EXPORT = LEAF
CHILDREN = ("crypto_bls_key_validate_point",)
SIZES = {"arm64": 0x5c, "riscv64": 0x4e, "x86_64": 0x42}
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}


def public_entry(path, platform, nm, size):
    symbols = subprocess.check_output([nm, *(["-S"] if platform == "linux" else []), "-n", str(path)], text=True).splitlines()
    export = ("_" if platform == "macos" else "") + LEAF
    matches = [row.split() for row in symbols if row.split()[-1:] == [export]]
    require(len(matches) == 1 and matches[0][-2] == "T", f"{path}: missing public entry")
    entry = int(matches[0][0], 16)
    if platform == "linux":
        require(int(matches[0][1], 16) == size, f"{path}: public entry size differs")
    return entry


def inspect(path, platform, isa, nm, objdump):
    size = SIZES[isa]
    entry = public_entry(path, platform, nm, size)
    raw = code_at(path, platform, isa, entry, size, LEAF)
    suffix = elf_executable_bytes(path, entry + size, 2) if isa == "riscv64" else b""
    code = chunks(path, entry, raw, isa, objdump)
    child_entries = [BINDER.symbol(path, nm, leaf=name, elf=platform == "linux")[0]
                     for name in CHILDREN]
    decoded_calls = calls(code, entry, isa)
    require([target for _, target in decoded_calls] == child_entries,
            f"{path}: unexpected BLS key validation call targets")
    return code, [site for site, _ in decoded_calls], [target - entry for target in child_entries], suffix


def image_source(images):
    namespace = "Crypto.BlsKeyValidate.Image"
    lines = [f"namespace {namespace}"]
    for profile, tag in TAGS.items():
        code, sites, deltas, suffix = images[profile]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for name, delta in zip(("Point",), deltas):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]," for insn in code)
        lines.append("]")
        if suffix:
            lines.append(f"def {tag}FetchSuffix : Array UInt8 := #[" +
                         ", ".join(f"0x{byte:02x}" for byte in suffix) + "]")
    return "\n".join([*lines, "", f"end {namespace}", ""])


def check(build, nm, root, *, generate=False):
    script = root / "tests" / "runner" / "check_bls_key_validate_point_linked_images.py"
    point = json.loads(subprocess.check_output([sys.executable, "-I", str(script), "--build", str(build)]))
    require(len(point) == 13, "the linked callee must cover all thirteen profiles")
    images, report = {}, {}
    with TemporaryDirectory(prefix="bls-key-validate-linked-") as scratch:
        for profile, callee in point.items():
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
                   "children": {"key_validate_point": callee}}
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
