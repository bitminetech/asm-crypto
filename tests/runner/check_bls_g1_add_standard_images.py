#!/usr/bin/env python3
"""Bind G1 addition and its conforming children across all 13 build profiles."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g1_add_linked_images as old
import check_bls_g1_add_select_images as selector

# The existing doubling checker configures a shared legacy helper at import.
# Save and restore that helper so another checker can run in the same process.
_double_names = ("LEAF", "SIZES", "CALLEES", "ORDER")
_legacy_double = {name: getattr(old.double, name) for name in _double_names}
import check_bls_g1_double_standard_images as double
_standard_double = {name: getattr(old.double, name) for name in _double_names}
for _name, _value in _legacy_double.items():
    setattr(old.double, _name, _value)

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/BlsG1AddStandardImage.lean"


def source(images):
    lines = ["namespace Crypto.BlsG1Add.StandardImage", ""]
    for key, tag in (("x86_64", "x86"), ("x86_64-adx", "x86ADX"),
                     ("arm64", "arm64"), ("riscv64", "riscv")):
        chunks, sites, deltas = images[key]
        lines.append(f"def {tag}Calls : List Nat := {list(sites)}")
        for name, delta in zip(("Add", "Sub", "Mul", "Double", "Select"), deltas):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{x:02x}" for x in chunk) + "]," for chunk in chunks)
        lines.extend(["]", ""])
    return "\n".join(lines + ["end Crypto.BlsG1Add.StandardImage", ""])


def inspect(path, os_name, isa, nm):
    entry, raw = old.public_wrapper(path, os_name, isa, nm)
    chunks = old.double.sub.chunks(path, entry, raw, isa, "llvm-objdump")
    calls = old.calls(chunks, entry, isa)
    rows = subprocess.check_output([nm, "-n", str(path)], text=True).splitlines()
    symbols = {}
    for row in rows:
        fields = row.split()
        if len(fields) >= 3:
            name = fields[-1].removeprefix("_")
            if name in {"crypto_bls_fp_add_standard", "crypto_bls_fp_sub_standard",
                        "crypto_bls_fp_mul_standard", "crypto_bls_g1_double",
                        "crypto_bls_g1_add_select"}:
                if name in symbols:
                    raise ValueError(f"{path}: duplicate symbol {name}")
                symbols[name] = int(fields[0], 16)
    names = ("add", "sub", "mul", "double", "select")
    labels = ["crypto_bls_fp_" + op + "_standard" for op in names[:3]] + [
        "crypto_bls_g1_double", "crypto_bls_g1_add_select"]
    targets = dict(zip(names, (symbols[label] for label in labels)))
    old.require([address for _, address in calls] == [targets[name] for name in old.ORDER],
                f"{path}: G1 addition call targets differ")
    return chunks, tuple(site for site, _ in calls), tuple(targets[name] - entry for name in names)


def check(build, nm, root, *, generate=False):
    build, root = Path(build), Path(root)
    old.require(build.resolve() == (root / "build").resolve(), "build must be candidate build")
    # Each checker independently verifies archive membership, linked child bodies,
    # child call targets, constants, and runner images for every profile.
    saved_members = double.add.artifacts.CORE_OBJECTS
    saved_double = {name: getattr(old.double, name) for name in _double_names}
    saved_mul_leaf, saved_mul_layout = double.mul.LEAF, double.mul.LAYOUT.copy()
    try:
        double.add.artifacts.CORE_OBJECTS = tuple(
            name + ".o" for name in ("sha256", "keccak", "hmac", "aes", "secp256k1", "chacha20",
                                     "x25519", "p256", "sha512", "ed25519", "bls12381"))
        chosen = selector.check(build, nm, root)
        for name, value in _standard_double.items():
            setattr(old.double, name, value)
        child = double.check(build, nm, root)
    finally:
        double.add.artifacts.CORE_OBJECTS = saved_members
        double.mul.LEAF, double.mul.LAYOUT = saved_mul_leaf, saved_mul_layout
        for name, value in saved_double.items():
            setattr(old.double, name, value)
    expected = {f"{os_name}-{isa}" for isa in ("x86_64", "arm64", "riscv64")
                for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos"))}
    expected |= {name + "-sha" for name in expected if name != "linux-riscv64"}
    old.require(set(child) == expected and set(chosen) == expected, "child profile set differs")
    images, report = {}, {}
    with TemporaryDirectory() as temporary:
        for isa in ("x86_64", "arm64", "riscv64"):
            for fast in ((False,) if isa == "riscv64" else (False, True)):
                for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
                    target = f"{os_name}-{isa}" + ("-sha" if fast else "")
                    folder = build / f"{os_name}-{isa}"
                    archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
                    export = ("_" if os_name == "macos" else "") + old.LEAF
                    probe = Path(temporary) / target
                    old.relink(isa, os_name, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    model = inspect(probe, os_name, isa, nm)
                    key = isa + ("-adx" if fast and isa == "x86_64" else "")
                    old.require(images.setdefault(key, model) == model, f"{target}: linked wrapper differs")
                    if os_name != "macos":
                        suffix = ".exe" if os_name == "windows" else ""
                        runner = folder / (("runner-sha" if fast else "runner") + suffix)
                        old.require(inspect(runner, os_name, isa, nm) == model, f"{target}: runner differs")
                    report[target] = {
                        "archive_sha256": child[target]["archive_sha256"],
                        "object_sha256": child[target]["object_sha256"],
                        "relink_sha256": old.BINDER.sha256(probe.read_bytes()),
                        "wrapper_sha256": old.BINDER.sha256(b"".join(model[0])),
                        "call_sites": model[1], "callee_deltas": model[2],
                        "double": child[target], "selector": chosen[target],
                    }
    old.require(set(report) == expected, "G1 addition profile set differs")
    generated = source(images)
    if generate:
        (root / IMAGE).write_text(generated)
    else:
        old.require((root / IMAGE).read_text() == generated, "G1 addition image differs")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(ROOT / "build", "llvm-nm", ROOT, generate=args.generate), sort_keys=True))
