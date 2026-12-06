#!/usr/bin/env python3
"""Bind G2 addition and its caller edges on all seven native targets."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp12_cyclotomic_square_linked_images import calls
import check_bls_g2_double_linked_images as double

LEAF = "crypto_bls_g2_add"
MODEL = "lean/Models/BlsG2AddImage.lean"
SIZES = {"arm64": 1268, "x86_64": 1883, "riscv64": 720}
CALLERS = {
    "crypto_bls_g2_mul": (1, {"arm64": 748, "x86_64": 1994, "riscv64": 396}),
    "crypto_bls_clear_cofactor": (5, {"arm64": 244, "x86_64": 310, "riscv64": 220}),
    "crypto_bls_hash_to_g2_point": (1, {"arm64": 244, "x86_64": 314, "riscv64": 228}),
    "crypto_bls_aggregate": (1, {"arm64": 344, "x86_64": 477, "riscv64": 398}),
    "crypto_bls_miller_add": (1, {"arm64": 448, "x86_64": 795, "riscv64": 342}),
    "crypto_kzg_verify_impl": (1, {"arm64": 716, "x86_64": 1684, "riscv64": 480}),
}
OPERATIONS = ("add", "sub", "square", "mul")
ORDER = ("square", "square", "mul", "mul", "mul", "mul", "mul", "mul",
         "sub", "add", "square", "mul", "sub", "add", "mul", "square",
         "sub", "sub", "sub", "sub", "mul", "add", "mul", "sub", "add",
         "square", "sub", "sub", "mul", "double")
MONTGOMERY_ONE = ((1 << 384) % int.from_bytes(double.scalar_add.CONSTANT, "little")).to_bytes(48, "little")


def caller_region(path, os_name, isa, caller, size, nm):
    if caller != "crypto_bls_aggregate":
        return region(os_name, path, isa, caller, size, nm)
    flags = ["-S", "-n"] if os_name == "linux" else ["-n"]
    symbols = subprocess.check_output([nm, *flags, path], text=True).splitlines()
    exported = ("_" if os_name == "macos" else "") + caller
    rows = [line.split() for line in symbols if line.split()[-1:] == [exported]]
    require(len(rows) == 1 and rows[0][-2] in ("T", "t"), f"{path}: missing {caller}")
    entry = int(rows[0][0], 16)
    if os_name == "linux":
        require(int(rows[0][1], 16) == size, f"{path}: incorrect {caller} size")
        return entry, double.artifact.elf_executable_bytes(path, entry, size)
    reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
    return entry, reader(path, isa, entry, size, leaf=caller)


def inspect(path, os_name, isa, child_models, scalar, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = double.artifact.chunks(path, entry, raw, isa, objdump)
    targets = {
        name: double.bind_callee(path, os_name, isa, callee, child_models[callee], nm)
        for name, callee in zip(OPERATIONS, double.CALLEES)
    }
    targets["double"], _ = region(os_name, path, isa, double.LEAF, double.SIZES[isa], nm)
    double.inspect(path, os_name, isa, child_models, nm, objdump)
    branches = calls(code, entry, isa)
    require([callee for _, callee in branches] == [targets[name] for name in ORDER],
            f"{path}: unexpected ordered G2 addition callees")
    scalar_addr, _ = region(os_name, path, isa, double.scalar_add.LEAF, double.scalar_add.LAYOUT[isa][1], nm)
    one = scalar_addr + scalar[isa][1] + 56
    if os_name == "linux":
        one_bytes = double.artifact.elf_executable_bytes(path, one, 48)
    else:
        reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
        one_bytes = reader(path, isa, one, 48, leaf="Montgomery one")
    require(one_bytes == MONTGOMERY_ONE, f"{path}: Montgomery one differs")
    caller_sites = {}
    for caller, (count, sizes) in CALLERS.items():
        address, body = caller_region(path, os_name, isa, caller, sizes[isa], nm)
        instructions = double.artifact.chunks(path, address, body, isa, objdump)
        sites = {site for site, target in calls(instructions, address, isa) if target == entry}
        require(len(sites) == count, f"{path}: expected {count} calls to {LEAF} in {caller}")
        cursor = 0
        pinned = []
        for i, instruction in enumerate(instructions):
            if cursor in sites:
                setup = instructions[i - 3:i + 1]
                require(len(setup) == 4, f"{path}: incomplete caller ABI setup in {caller}")
                pinned.append((cursor, b"".join(setup).hex()))
            cursor += len(instruction)
        require(len(pinned) == count, f"{path}: caller setup is incomplete in {caller}")
        caller_sites[caller] = pinned
    return code, tuple(site for site, _ in branches), tuple(target - entry for target in targets.values()), one - entry, caller_sites


def image_source(images):
    lines = ["namespace Crypto.BlsG2Add", ""]
    for isa, tag in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, deltas, one, caller_sites = images[isa]
        lines.append(f"def {tag}Calls : List Nat := {list(sites)}")
        for name, delta in zip(("Add", "Sub", "Square", "Mul", "Double"), deltas):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}MontgomeryOneDelta : Int := {one}")
        for caller, pinned in caller_sites.items():
            identifier = "".join(part.title() for part in caller.removeprefix("crypto_").split("_"))
            edges = ", ".join(f'({site}, "{setup}")' for site, setup in pinned)
            lines.append(f"def {tag}{identifier}Calls : List (Nat × String) := [{edges}]")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in item) + "]," for item in code)
        lines.extend(("]", ""))
    return "\n".join(lines + ["end Crypto.BlsG2Add", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link",
          ld64="ld64.lld", generate=None):
    double.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    models = {
        callee: callee.verify(build, nm, objdump, lld, lld_link, ld64)[1]
        for callee in double.CALLEES
    }
    scalar = double.scalar_add.verify(build, nm, objdump, lld, lld_link, ld64)[1]
    images, report = {}, {}
    with TemporaryDirectory() as temporary:
        for isa in SIZES:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "windows", "macos"):
                target = f"{os_name}-{isa}"
                folder = build / target
                obj, archive = folder / double.scalar_add.MEMBER, folder / "libasm-crypto.a"
                standalone, raw_archive = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + double.scalar_add.EXPORTED
                require(BINDER.archive_object(raw_archive, double.scalar_add.MEMBER) == standalone,
                        f"{target}: archive member differs")
                selected = BINDER.archive_binding(os_name, raw_archive, standalone, export.encode(), double.scalar_add.MEMBER)
                probe = Path(temporary) / target
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, models, scalar, nm, objdump)
                require(images.setdefault(isa, model) == model, f"{target}: shared G2 addition image differs")
                if os_name != "macos":
                    runner = folder / ("runner" if os_name == "linux" else "runner.exe")
                    require(inspect(runner, os_name, isa, models, scalar, nm, objdump) == model,
                            f"{target}: runner G2 addition image differs")
                report[target] = {
                    "archive_sha256": BINDER.sha256(raw_archive), "object_sha256": BINDER.sha256(standalone),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()), "archive_member_offset": selected,
                    "code_sha256": BINDER.sha256(b"".join(model[0])), "call_sites": model[1],
                    "callee_deltas": model[2], "caller_sites": model[4],
                }
    generated = image_source(images)
    if generate is not None:
        generate.write_text(generated)
    else:
        require((root / MODEL).read_text() == generated, "checked G2 addition image differs")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
