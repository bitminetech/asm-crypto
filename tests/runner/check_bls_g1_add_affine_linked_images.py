#!/usr/bin/env python3
"""Bind mixed G1 addition and its caller edges on all seven native targets."""

import argparse
from concurrent.futures import ThreadPoolExecutor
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
SIZES = {"arm64": 0x3E8, "x86_64": 0x693, "riscv64": 0x2AC}
CALLERS = {
    "crypto_bls_aggregate_keys": {"arm64": 0x150, "x86_64": 0x240, "riscv64": 0xF2},
    "crypto_bls_fast_aggregate_verify_cached": {"arm64": 0x2C4, "x86_64": 0x40C, "riscv64": 0x1D0},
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


def inspect(path, os_name, isa, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = double.sub.chunks(path, entry, raw, isa, objdump)
    labels = ["crypto_bls_fp_" + op + "_standard" for op in OPERATIONS] + [
        "crypto_bls_g1_double", "crypto_bls_g1_add"]
    symbols = {}
    for line in subprocess.check_output([nm, "-n", path], text=True).splitlines():
        row = line.split()
        if len(row) != 3 or row[-1].removeprefix("_") not in labels:
            continue
        name = row[-1].removeprefix("_")
        require(name not in symbols and row[1] in ("t", "T"), f"{path}: ambiguous {name}")
        symbols[name] = int(row[0], 16)
    require(set(symbols) == set(labels), f"{path}: missing mixed-addition targets")
    targets = dict(zip((*OPERATIONS, "double"), (symbols[key] for key in labels[:-1]), strict=True))
    if isa == "riscv64":
        require(double.sub.elf_executable_bytes(path, entry + len(raw), 2) == bytes.fromhex("0100"),
                f"{path}: mixed-addition return fetch suffix differs")
    branches = calls(code, entry, isa)
    require([callee for _, callee in branches] == [targets[name] for name in ORDER],
            f"{path}: unexpected ordered affine-addition callees")
    one = symbols["crypto_bls_g1_add"] + {"arm64": 54336, "x86_64": 67528, "riscv64": 38448}[isa]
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
    for isa, tag in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv"), ("x86_64-adx", "x86ADX")):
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
    # Run the standard doubling and field checks isolated from the legacy
    # verifier's module-level image selection.
    verify = Path(__file__).with_name("check_bls_g1_double_standard_images.py")
    driver = """import sys,json,importlib.util
from pathlib import Path
spec = importlib.util.spec_from_file_location("g1_double_standard", sys.argv[1])
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
print(json.dumps(module.check(Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4]))))"""
    children = json.loads(subprocess.check_output(
        [sys.executable, "-I", "-c", driver, verify, build, nm, root], text=True))

    def inspect_isa(isa):
        images, report = {}, {}
        with TemporaryDirectory() as temporary:
            for target, child in children.items():
                normal = target.removesuffix("-sha")
                os_name, arch = normal.split("-", 1)
                if arch != isa:
                    continue
                suffix = target[len(normal):]
                folder = build / normal
                archive = folder / f"libasm-crypto{suffix}.a"
                export = ("_" if os_name == "macos" else "") + double.add.EXPORTED
                probe = Path(temporary) / target
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, nm, objdump)
                key = "x86_64-adx" if suffix and isa == "x86_64" else isa
                require(images.setdefault(key, model) == model, f"{target}: mixed-addition model differs")
                record = {
                    "archive_sha256": child["archive_sha256"], "object_sha256": child["object_sha256"],
                    "relink_sha256": BINDER.sha256(probe.read_bytes()), "child": child,
                    "code_sha256": BINDER.sha256(b"".join(model[0])), "call_sites": model[1],
                    "callee_deltas": model[2], "caller_sites": model[4], "one_delta": model[3],
                }
                if os_name != "macos":
                    runner = folder / ("runner" + suffix + (".exe" if os_name == "windows" else ""))
                    require(inspect(runner, os_name, isa, nm, objdump) == model,
                            f"{target}: runner mixed-addition image differs")
                    record["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                report[target] = record
        return images, report

    images, report = {}, {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        for models, entries in pool.map(inspect_isa, SIZES):
            images.update(models)
            report.update(entries)
    require(len(report) == 13 and len(images) == 4, "missing mixed-addition profiles")
    source = image_source(images)
    if generate:
        generate.write_text(source)
    else:
        require(source == (root / MODEL).read_text(), "mixed-addition image differs from Lean")
    return json.loads(json.dumps(report))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
