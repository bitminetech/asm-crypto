#!/usr/bin/env python3
"""Bind G1 addition, its selector and the checked native children."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp12_cyclotomic_square_linked_images import calls
import check_bls_g1_double_linked_images as double

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_g1_add"
SELECT = "crypto_bls_g1_add_select"
MODEL = "lean/Models/BlsG1AddImage.lean"
WRAPPER = {"arm64": 0x28C, "x86_64": 0x44A, "riscv64": 0x1DC}
PAD = {"arm64": 0x218, "x86_64": 0x419, "riscv64": 0x10E}
MODULUS = int.from_bytes(double.add.CONSTANT, "little")
MONTGOMERY_ONE = ((1 << 384) % MODULUS).to_bytes(48, "little")
SELECTOR = {"arm64": 0x1D8, "x86_64": 0x283, "riscv64": 0x12A}
# The field plan uses precisely this ordered sequence of leaf operations.
ORDER = (
    "mul", "mul", "mul", "mul", "mul", "mul", "mul", "mul",
    "sub", "add", "mul", "mul", "sub", "add", "mul", "mul", "sub", "sub",
    "sub", "sub", "mul", "add", "mul", "sub", "add", "mul", "sub", "sub", "mul",
    "double", "select",
)


def public_wrapper(path, os_name, isa, nm):
    flags = ["-S", "-n"] if os_name == "linux" else ["-n"]
    symbols = subprocess.check_output([nm, *flags, path], text=True).splitlines()
    found = [row.split() for row in symbols if row.split()[-1:] in ([LEAF], ["_" + LEAF])]
    require(len(found) == 1 and found[0][-2] in ("T", "t"),
            f"{path}: missing unique linked G1 addition code symbol")
    entry = int(found[0][0], 16)
    size = WRAPPER[isa]
    if os_name == "linux":
        machine = struct.unpack_from("<H", path.read_bytes(), 18)[0]
        require(machine == double.add.LAYOUT[isa][0] and found[0][-2] == "T" and
                int(found[0][1], 16) == size + PAD[isa],
                f"{path}: linked public G1 addition symbol type or size differs")
        raw = double.sub.elf_executable_bytes(path, entry, size)
    else:
        reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
        raw = reader(path, isa, entry, size, leaf=LEAF)
    return entry, raw


def inspect(path, os_name, isa, models, args):
    entry, raw = public_wrapper(path, os_name, isa, args.nm)
    choose, select = region(os_name, path, isa, SELECT, SELECTOR[isa], args.nm)
    native_double, _ = region(os_name, path, isa, double.LEAF, double.SIZES[isa], args.nm)
    main = double.sub.chunks(path, entry, raw, isa, args.objdump)
    tail = double.sub.chunks(path, choose, select, isa, args.objdump)
    targets = {name: double.bind_callee(path, os_name, isa, callee, models[callee], args.nm)
               for name, callee in zip(("add", "sub", "mul"), double.CALLEES)}
    one = targets["add"] + models[double.add][isa][1] + 56
    if os_name == "linux":
        constant = double.sub.elf_executable_bytes(path, one, len(MONTGOMERY_ONE))
    else:
        reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
        constant = reader(path, isa, one, len(MONTGOMERY_ONE), leaf="Montgomery one")
    require(constant == MONTGOMERY_ONE, f"{path}: linked Montgomery one differs")
    targets.update(double=native_double, select=choose)
    double.inspect(path, os_name, isa, models, args.nm, args.objdump)
    branches = calls(main, entry, isa)
    require([target for _, target in branches] == [targets[name] for name in ORDER],
            f"{path}: unexpected calls from G1 addition")
    require(not calls(tail, choose, isa), f"{path}: G1 selection must remain a leaf")
    return main, tail, tuple(site for site, _ in branches), tuple(address - entry for address in targets.values())


def image_source(images):
    lines = ["namespace Crypto.BlsG1Add", ""]
    for isa, tag in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        main, select, sites, deltas = images[isa]
        lines.append(f"def {tag}Calls : List Nat := {list(sites)}")
        for name, delta in zip(("Add", "Sub", "Mul", "Double", "Select"), deltas):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        for name, instructions in (("Instructions", main), ("SelectInstructions", select)):
            lines.append(f"def {tag}{name} : List (Array UInt8) := [")
            lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "],"
                         for insn in instructions)
            lines.extend(("]", ""))
    return "\n".join(lines + ["end Crypto.BlsG1Add", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link",
          ld64="ld64.lld", generate=None):
    args = argparse.Namespace(build=build, nm=nm, objdump=objdump, lld=lld, lld_link=lld_link,
                              ld64=ld64, generate=generate)
    bindings = {callee: callee.verify(args.build, args.nm, args.objdump, args.lld, args.lld_link, args.ld64)
                for callee in double.CALLEES}
    models = {callee: binding[1] for callee, binding in bindings.items()}
    images, report = {}, {}
    with TemporaryDirectory() as tmp:
        for isa in WRAPPER:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "windows", "macos"):
                target = f"{os_name}-{isa}"
                folder = args.build / target
                obj, archive = folder / double.add.MEMBER, folder / "libasm-crypto.a"
                standalone, raw_archive = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + LEAF
                require(BINDER.archive_object(raw_archive, double.add.MEMBER) == standalone,
                        f"{target}: archive member differs")
                selected = BINDER.archive_binding(os_name, raw_archive, standalone, export.encode(), double.add.MEMBER)
                probe = Path(tmp) / target
                relink(isa, os_name, archive, probe, export, args.lld, args.lld_link, args.ld64)
                model = inspect(probe, os_name, isa, models, args)
                require(images.setdefault(isa, model) == model, f"{target}: shared G1 addition image differs")
                if os_name != "macos":
                    runner = folder / ("runner" if os_name == "linux" else "runner.exe")
                    require(inspect(runner, os_name, isa, models, args) == model, f"{target}: runner code differs")
                report[target] = {
                    "archive_sha256": BINDER.sha256(raw_archive), "object_sha256": BINDER.sha256(standalone),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()), "archive_member_offset": selected,
                    "wrapper_sha256": BINDER.sha256(b"".join(model[0])),
                    "selector_sha256": BINDER.sha256(b"".join(model[1])),
                    "call_sites": model[2], "callee_deltas": model[3],
                }
    expected = image_source(images)
    if args.generate:
        args.generate.write_text(expected)
    else:
        require((root / MODEL).read_text() == expected, "checked G1 addition model differs")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--lld-link", default="lld-link")
    parser.add_argument("--ld64", default="ld64.lld")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, ROOT, objdump=args.objdump, lld=args.lld,
                           lld_link=args.lld_link, ld64=args.ld64, generate=args.generate),
                     indent=2, sort_keys=True))
