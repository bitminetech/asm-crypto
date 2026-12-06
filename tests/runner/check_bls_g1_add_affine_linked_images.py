#!/usr/bin/env python3
"""Bind mixed G1 addition and its caller edges on all seven native targets."""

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
import check_bls_g1_double_linked_images as double

LEAF = "crypto_bls_g1_add_affine"
MODEL = "lean/Models/BlsG1AddAffineImage.lean"
SIZES = {"arm64": 0x3E8, "x86_64": 0x68D, "riscv64": 0x2AC}
CALLERS = {
    "crypto_bls_aggregate_keys": {"arm64": 0x150, "x86_64": 0x239, "riscv64": 0xFC},
    "crypto_bls_fast_aggregate_verify_cached": {"arm64": 0x2FC, "x86_64": 0x4BE, "riscv64": 0x1F4},
}
OPERATIONS = ("add", "sub", "mul")
ORDER = ("mul", "mul", "mul", "mul", "double",
         "sub", "mul", "add", "add", "mul", "sub", "add", "mul", "mul",
         "sub", "sub", "sub", "sub", "mul", "mul", "add", "sub", "add", "mul", "sub", "sub")
MONTGOMERY_ONE = ((1 << 384) % int.from_bytes(double.add.CONSTANT, "little")).to_bytes(48, "little")


def caller_region(path, os_name, isa, caller, size, nm):
    if caller == "crypto_bls_aggregate_keys":
        return region(os_name, path, isa, caller, size, nm)
    flags = ["-S", "-n"] if os_name == "linux" else ["-n"]
    symbols = subprocess.check_output([nm, *flags, path], text=True).splitlines()
    exported = ("_" if os_name == "macos" else "") + caller
    rows = [line.split() for line in symbols if line.split()[-1:] == [exported]]
    require(len(rows) == 1 and rows[0][-2] in ("T", "t"), f"{path}: missing {caller}")
    entry = int(rows[0][0], 16)
    if os_name == "linux":
        require(int(rows[0][1], 16) == size, f"{path}: incorrect {caller} size")
        return entry, double.sub.elf_executable_bytes(path, entry, size)
    reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
    return entry, reader(path, isa, entry, size, leaf=caller)


def inspect(path, os_name, isa, scalar_models, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = double.sub.chunks(path, entry, raw, isa, objdump)
    targets = {
        name: double.bind_callee(path, os_name, isa, callee, scalar_models[callee], nm)
        for name, callee in zip(OPERATIONS, double.CALLEES)
    }
    targets["double"], _ = region(os_name, path, isa, double.LEAF, double.SIZES[isa], nm)
    double.inspect(path, os_name, isa, scalar_models, nm, objdump)
    branches = calls(code, entry, isa)
    require([callee for _, callee in branches] == [targets[name] for name in ORDER],
            f"{path}: unexpected ordered affine-addition callees")
    one = targets["add"] + scalar_models[double.add][isa][1] + 56
    if os_name == "linux":
        one_bytes = double.sub.elf_executable_bytes(path, one, 48)
    else:
        reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
        one_bytes = reader(path, isa, one, 48, leaf="Montgomery one")
    require(one_bytes == MONTGOMERY_ONE, f"{path}: Montgomery one differs")
    caller_sites = {}
    for caller, sizes in CALLERS.items():
        address, body = caller_region(path, os_name, isa, caller, sizes[isa], nm)
        instructions = double.sub.chunks(path, address, body, isa, objdump)
        sites = [site for site, target in calls(instructions, address, isa) if target == entry]
        require(len(sites) == 1, f"{path}: expected one call to {LEAF} in {caller}")
        site, = sites
        cursor = 0
        for i, instruction in enumerate(instructions):
            if cursor == site:
                setup = instructions[i - 3:i + 1]
                require(len(setup) == 4, f"{path}: incomplete caller ABI setup in {caller}")
                caller_sites[caller] = (site, b"".join(setup).hex())
                break
            cursor += len(instruction)
        require(caller in caller_sites, f"{path}: caller setup is missing")
    return code, tuple(site for site, _ in branches), tuple(target - entry for target in targets.values()), one - entry, caller_sites


def image_source(images):
    lines = ["namespace Crypto.BlsG1AddAffine", ""]
    for isa, tag in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, deltas, one, caller_sites = images[isa]
        lines.append(f"def {tag}Calls : List Nat := {list(sites)}")
        for name, delta in zip(("Add", "Sub", "Mul", "Double"), deltas):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}MontgomeryOneDelta : Int := {one}")
        for tag_suffix, (site, setup) in zip(("AggregateKeys", "CachedVerify"), caller_sites.values()):
            lines.append(f"def {tag}{tag_suffix}Call : Nat × String := ({site}, \"{setup}\")")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in item) + "]," for item in code)
        lines.extend(("]", ""))
    return "\n".join(lines + ["end Crypto.BlsG1AddAffine", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link",
          ld64="ld64.lld", generate=None):
    double.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    models = {
        callee: callee.verify(build, nm, objdump, lld, lld_link, ld64)[1]
        for callee in double.CALLEES
    }
    images, report = {}, {}
    with TemporaryDirectory() as temporary:
        for isa in SIZES:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "windows", "macos"):
                target = f"{os_name}-{isa}"
                folder = build / target
                obj, archive = folder / double.add.MEMBER, folder / "libasm-crypto.a"
                standalone, raw_archive = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + double.add.EXPORTED
                require(BINDER.archive_object(raw_archive, double.add.MEMBER) == standalone,
                        f"{target}: archive member differs")
                selected = BINDER.archive_binding(os_name, raw_archive, standalone, export.encode(), double.add.MEMBER)
                probe = Path(temporary) / target
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, models, nm, objdump)
                require(images.setdefault(isa, model) == model, f"{target}: shared affine-addition image differs")
                if os_name != "macos":
                    runner = folder / ("runner" if os_name == "linux" else "runner.exe")
                    require(inspect(runner, os_name, isa, models, nm, objdump) == model,
                            f"{target}: runner affine-addition image differs")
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
        require((root / MODEL).read_text() == generated, "checked affine-addition image differs")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
