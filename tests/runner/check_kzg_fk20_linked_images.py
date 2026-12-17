#!/usr/bin/env python3
"""Bind the FK20, the padding and transform literals and all six calls to the shipped libraries."""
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

from check_kzg_fr_inverse_linked_images import code_at, find_local, PUBLIC
from check_kzg_bit_reversal_linked_images import input_address
import check_kzg_bit_reversal_linked_images as reversal
import check_kzg_extended_cells_linked_images as extended
import check_kzg_g1_lincomb_linked_images as lincomb
import check_kzg_g1_fft_linked_images as fft
import check_kzg_roots_of_unity_linked_images as roots
import check_bls_g1_compress_linked_images as compress

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/KzgFk20Image.lean")
LEAF = "crypto_kzg_fk20"
ENTRY_EXPORT = PUBLIC
CHILDREN = (extended.SYMBOL, lincomb.LEAF, roots.WRAPPER, fft.LEAF, reversal.LEAF, compress.ENTRY)
SIZES = {"arm64": 400, "x86_64": 505, "riscv64": 406}
POOLS = {
    "arm64": ((180, 11), (216, 11), (292, 0), (304, 1), (324, 1), (328, 2)),
    "x86_64": ((191, 1), (247, 1), (380, 7), (400, 6), (428, 6), (435, 2)),
    "riscv64": ((168, 29), (202, 29), (280, 10), (294, 11), (320, 11), (328, 12)),
}
ONE = lincomb.INFINITY[:48]
ORDER = (128).to_bytes(8, "little")
STRIDE = (144).to_bytes(8, "little")
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}


def inspect(path, platform, isa, nm, objdump, receipts):
    size = SIZES[isa]
    entry = find_local(path, LEAF, nm, size if platform == "linux" else None)
    raw = code_at(path, platform, isa, entry, size, LEAF)
    suffix = elf_executable_bytes(path, entry + size, 2) if isa == "riscv64" else b""
    code = chunks(path, entry, raw, isa, objdump)
    def read(address, length):
        return code_at(path, platform, isa, address, length, LEAF)

    pointers = [input_address(read, isa, entry + site, reg) for site, reg in POOLS[isa]]
    one, copy, order, count, again, stride = pointers
    require(one == copy and count == again, f"{path}: inconsistent FK20 literal addresses")
    one += 0 if isa == "x86_64" else 56
    for address, value, label in ((one, ONE, "Montgomery one"), (order, ORDER, "root order"),
                                  (count, ORDER, "point count"), (stride, STRIDE, "point stride")):
        require(address % 8 == 0 and read(address, len(value)) == value, f"{path}: wrong FK20 {label}")
    sizes = (extended.LAYOUT[isa][1], lincomb.SIZES[isa], roots.LAYOUT[isa][1], fft.SIZES[isa],
             reversal.LAYOUT[isa][2], compress.SIZES[isa])
    keys = ("instruction_sha256", "wrapper_sha256", "instruction_sha256",
            "wrapper_sha256", "instruction_sha256", "code_sha256")
    destinations = []
    for name, length, key in zip(CHILDREN, sizes, keys, strict=True):
        if name == compress.ENTRY:
            address, raw_child = compress.entry_region(path, platform, isa, nm)
        else:
            address = find_local(path, name, nm, length if platform == "linux" else None)
            raw_child = read(address, length)
        require(len(raw_child) == length and BINDER.sha256(raw_child) == receipts[name][key],
                f"{path}: called {name} differs from its verified image")
        destinations.append(address)
    decoded_calls = calls(code, entry, isa)
    require([target for _, target in decoded_calls] == destinations,
            f"{path}: unexpected KZG FK20 call targets")
    return code, [site for site, _ in decoded_calls], [
        a - entry for a in (*destinations, pointers[0], order, count, stride)], suffix


def image_source(images):
    namespace = "Crypto.Kzg.Fk20.Image"
    lines = [f"namespace {namespace}"]
    for profile, tag in TAGS.items():
        code, sites, deltas, suffix = images[profile]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for name, delta in zip(("Extended", "Lincomb", "Roots", "Fft", "Reversal", "Compress", "Record", "Order", "Count", "Stride"), deltas, strict=True):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]," for insn in code)
        lines.append("]")
        if suffix:
            lines.append(f"def {tag}FetchSuffix : Array UInt8 := #[" +
                         ", ".join(f"0x{byte:02x}" for byte in suffix) + "]")
    return "\n".join([*lines, "", f"end {namespace}", ""])


def check(build, nm, root, *, generate=False):
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(max_workers=6) as workers:
        jobs = [workers.submit(module.check, build, nm, root)
                for module in (extended, lincomb, roots, fft, reversal, compress)]
        children = [job.result() for job in jobs]
    validation = children[4]
    require(all(rows.keys() == validation.keys() for rows in children), "different callee profiles")
    require(len(validation) == 13, "bit reversal must cover all thirteen linked profiles")
    images, report = {}, {}
    with TemporaryDirectory(prefix="kzg-fk20-linked-") as scratch:
        for profile in validation:
            receipts = {name: rows[profile] for name, rows in zip(CHILDREN, children, strict=True)}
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
            require(all(callee["archive_sha256"] == archive_hash and callee["object_sha256"] == member_hash
                        for callee in (receipts[name] for name in CHILDREN)),
                    f"{profile}: linked caller and callee select different objects")
            probe = Path(scratch) / profile
            relink(isa, platform, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
            image = inspect(probe, platform, isa, nm, "llvm-objdump", receipts)
            model = isa + ("-adx" if isa == "x86_64" and fast else "")
            require(images.setdefault(model, image) == image, f"{profile}: FK20 wrapper image differs")
            code, sites, deltas, suffix = image
            row = {"archive_sha256": archive_hash, "object_sha256": member_hash,
                   "archive_member_offset": index, "relink_sha256": BINDER.sha256(probe.read_bytes()),
                   "wrapper_sha256": BINDER.sha256(b"".join(code)),
                   "fetch_suffix_hex": suffix.hex(), "call_sites": sites, "callee_deltas": deltas[:-4],
                   "literal_deltas": deltas[-4:], "one_sha256": BINDER.sha256(ONE),
                   "order": 128, "stride": 144,
                   "children": receipts}
            if platform != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, nm, "llvm-objdump", receipts) == image,
                        f"{profile}: runner FK20 image differs")
                row["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            report[profile] = row
    source = image_source(images)
    if generate:
        (root / MODEL).write_text(source)
    else:
        require((root / MODEL).read_text() == source, "FK20 profile differs from the Lean image")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
