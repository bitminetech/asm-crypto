#!/usr/bin/env python3
"""Bind each G2 decode wrapper to its uncompression and subgroup callees."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_bls_g2_uncompress_linked_images as parser_image
import check_bls_g2_in_subgroup_linked_images as subgroup_image
from check_bls_fp_pow_linked_images import data_at, local_symbols
from check_bls_fp_sub_linked_images import relocs_at
from check_kzg_fr_inverse_linked_images import find_local
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_bls_fp12_cyclotomic_square_linked_images import calls
from check_bls_fp_add_standard_linked_images import chunks, elf_executable_bytes

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/BlsG2DecodeImage.lean")
ENTRY = "crypto_bls_g2_decode"
CHILDREN = ("crypto_bls_g2_uncompress", "crypto_bls_g2_in_subgroup")
SIZES = {"arm64": 0x128, "riscv64": 0x90, "x86_64": 0x277}
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}


SUFFIX = bytes.fromhex("2971")


def object_binding(obj, platform, isa, image, nm):
    code, sites, _ = image
    entry = [int(row.split()[0], 16) for row in subprocess.check_output([nm, "-n", obj], text=True).splitlines()
             if row.split()[-2:] == ["T", ("_" if platform == "macos" else "") + ENTRY]]
    require(len(entry) == 1, f"{obj}: expected one G2 decode entry")
    start = entry[0]
    section = "__text" if platform == "macos" else ".text"
    size = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    text = bytes(BINDER.object_text("llvm-objdump", obj, section))
    raw = text[start:start + size]
    linked = b"".join(code)
    relocs = relocs_at(obj, start, size, section, "llvm-objdump")
    if isa == "riscv64":
        parser_image.verify_riscv(obj, raw, linked, start, sites, [], relocs, local_symbols(obj, nm), text,
                                  branches={0x2A: "R_RISCV_RVC_BRANCH", 0x3A: "R_RISCV_BRANCH"},
                                  targets_by_site=CHILDREN)
        return
    expected, patch = [], bytearray(linked)
    kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
            ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
            ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((platform, isa))
    if kind:
        for site, child in zip(sites, CHILDREN, strict=True):
            expected.append((site + int(isa == "x86_64"), kind, child))
            placeholder = bytes.fromhex("e800000000" if isa == "x86_64" else "00000094")
            patch[site:site + len(placeholder)] = placeholder
    require(sorted(relocs) == sorted(expected), f"{obj}: incorrect G2 decode relocations")
    require(bytes(patch) == raw, f"{obj}: G2 decode bytes changed outside relocations")


def inspect(path, platform, isa, nm, objdump, children):
    symbol = ("_" if platform == "macos" else "") + ENTRY
    symbols = subprocess.check_output([nm, "-S", "--defined-only", str(path)], text=True)
    entries = [line.split() for line in symbols.splitlines() if line.split()[-2:] == ["T", symbol]]
    require(len(entries) == 1, f"{path}: missing public G2 decode entry")
    entry = int(entries[0][0], 16)
    size = SIZES[isa]
    if platform == "linux":
        require(int(entries[0][1], 16) == size, f"{path}: wrong G2 decode ELF extent")
        raw = elf_executable_bytes(path, entry, size)
        if isa == "riscv64":
            # Sail may fetch four bytes at a compressed return instruction.
            require(elf_executable_bytes(path, entry + size, 2) == SUFFIX, f"{path}: fetch suffix differs")
    else:
        read = BINDER.macho_code_at if platform == "macos" else BINDER.pe_code_at
        raw = read(path, isa, entry, size, leaf=ENTRY)
    code = chunks(path, entry, raw, isa, objdump)
    child_entries = []
    for module, name, receipt in zip((parser_image, subgroup_image), CHILDREN, children, strict=True):
        extent = module.SIZES[isa]
        addr = find_local(path, name, nm, extent if platform == "linux" else None)
        body = data_at(path, platform, isa, addr, extent)
        require(BINDER.sha256(body) == receipt["code_sha256"], f"{path}: wrong code for {name}")
        child_entries.append(addr)
    decoded_calls = calls(code, entry, isa)
    require([target for _, target in decoded_calls] == child_entries,
            f"{path}: unexpected G2 decode call targets")
    return code, [site for site, _ in decoded_calls], [target - entry for target in child_entries]


def image_source(images):
    namespace = "Crypto.BlsG2Decode.Image"
    lines = [f"namespace {namespace}", "", "def riscvReturnFetchSuffix : Array UInt8 := #[41, 113]"]
    for profile, tag in TAGS.items():
        code, sites, deltas = images[profile]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for name, delta in zip(("Uncompress", "Subgroup"), deltas):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]," for insn in code)
        lines.append("]")
    return "\n".join([*lines, "", f"end {namespace}", ""])


def check(build, nm, root, *, generate=False):
    def child(name):
        script = root / "tests" / "runner" / f"check_bls_g2_{name}_linked_images.py"
        return json.loads(subprocess.check_output([sys.executable, "-I", str(script), "--build", str(build)]))

    with ThreadPoolExecutor(max_workers=2) as pool:
        uncompress, subgroup = pool.map(child, ("uncompress", "in_subgroup"))
    require(len(uncompress) == 13 and uncompress.keys() == subgroup.keys(),
            "the linked callees must cover the same thirteen profiles")
    images, report = {}, {}
    with TemporaryDirectory(prefix="bls-g2-decode-linked-") as scratch:
        for profile, parser in uncompress.items():
            platform, isa = profile.removesuffix("-sha").split("-")
            fast = profile.endswith("-sha")
            folder = build / f"{platform}-{isa}"
            archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
            member_name = "bls12381x.o" if isa == "x86_64" and fast else "bls12381.o"
            export = ("_" if platform == "macos" else "") + ENTRY
            member = (folder / member_name).read_bytes()
            library = archive.read_bytes()
            require(subprocess.check_output(["llvm-ar", "p", str(archive), member_name]) == member,
                    f"{profile}: the archive contains a different object")
            index = BINDER.archive_binding(platform, library, member, export.encode(), member_name)
            archive_hash = BINDER.sha256(library)
            member_hash = BINDER.sha256(member)
            predicate = subgroup[profile]
            group = predicate["children"]
            for callee in (parser, group["psi"], group["psi2"], group["signed"]["children"]["multiply"]["children"]):
                require(callee["archive_sha256"] == archive_hash and callee["object_sha256"] == member_hash,
                        f"{profile}: linked caller and callee select different objects")
            probe = Path(scratch) / profile
            relink(isa, platform, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
            image = inspect(probe, platform, isa, nm, "llvm-objdump", (parser, predicate))
            model = isa + ("-adx" if isa == "x86_64" and fast else "")
            require(images.setdefault(model, image) == image, f"{profile}: decode wrapper image differs")
            object_binding(folder / member_name, platform, isa, image, nm)
            code, sites, deltas = image
            row = {"archive_sha256": archive_hash, "object_sha256": member_hash,
                   "archive_member_offset": index, "relink_sha256": BINDER.sha256(probe.read_bytes()),
                   "wrapper_sha256": BINDER.sha256(b"".join(code)),
                   "return_fetch_suffix": SUFFIX.hex() if isa == "riscv64" else "",
                   "call_sites": sites, "callee_deltas": deltas,
                   "children": {"g2_uncompress": parser, "g2_in_subgroup": predicate}}
            if platform != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, nm, "llvm-objdump", (parser, predicate)) == image,
                        f"{profile}: runner decode image differs")
                row["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            report[profile] = row
    source = image_source(images)
    if generate:
        (root / MODEL).write_text(source)
    else:
        require((root / MODEL).read_text() == source, "decode profile differs from the Lean image")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
