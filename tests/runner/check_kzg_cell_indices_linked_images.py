#!/usr/bin/env python3
"""Bind the complete cell-index leaf and the three production calls on 13 profiles."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_hmac_linked_images import read_images
from check_kzg_fr_inverse_linked_images import call_target, code_at

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgCellIndicesImage.lean"
SYMBOL = "crypto_kzg_check_cell_indices"
CALLERS = (
    "crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge",
    "crypto_kzg_verify_cell_kzg_proof_batch",
    "crypto_kzg_recover_cells_and_kzg_proofs",
)
TARGETS = {
    "arm64": ("ARM64", 44, 183),
    "x86_64": ("X86_64", 39, 62),
    "riscv64": ("RISCV64", 30, 243),
}

# Each window ends at the call. The ARM and RV verify/recovery windows start
# before the list descriptor register is advanced to the array payload.
CALL_SETUP = {
    "arm64": (
        (0x114, "e00315aa 01430091"),
        (0xa4, "a1420091 a90640f9 b502098b c90640f9 d602098b  e90640f9 f702098b e00315aa"),
        (0x84, "81420091 890640f9 9402098b a90640f9 b502098b e00314aa"),
    ),
    "x86_64": (
        (0x124, "4c89e7 488d742408"),
        (0x8f, "4c89e7 488d742470"),
        (0x7e, "4889ef 488d3424"),
    ),
    "riscv64": (
        (0xf4, "4e85 93050b01"),
        (0x78, "93850901 83328900 1699 83b28900 9699 83328a00 169a 83b28a00 969a 4e85"),
        (0x6a, "93050901 83328900 1699 83b28900 9699 4a85"),
    ),
}


def recorded(source, namespace, size):
    declaration = rf"namespace {namespace}\s+def instructions : List \(Array UInt8\) := \[(.*?)^\]"
    match = re.search(declaration, source, re.M | re.S)
    require(match is not None, f"missing {namespace} KZG cell-index image")
    result = bytes(int(value, 16) for value in re.findall(r"0x([0-9a-f]{2})\b", match[1]))
    require(len(result) == size, f"{namespace} KZG cell-index image has the wrong size")
    return result


def call_bindings(path, platform, isa, nm, entry):
    symbols = {}
    for line in subprocess.check_output([nm, "-n", path], text=True).splitlines():
        fields = line.split()
        if len(fields) == 3 and fields[-1].removeprefix("_") in CALLERS:
            name = fields[-1].removeprefix("_")
            require(fields[1] == "T" and name not in symbols, f"{path}: unexpected symbol binding for {name}")
            symbols[name] = int(fields[0], 16)
    require(symbols.keys() == set(CALLERS), f"{path}: missing KZG cell-index callers")
    bindings = {}
    width = 5 if isa == "x86_64" else 4
    for name, (site, setup_hex) in zip(CALLERS, CALL_SETUP[isa], strict=True):
        permission_setup = bytes.fromhex(setup_hex)
        start = symbols[name] + site - len(permission_setup)
        raw = code_at(path, platform, isa, start, len(permission_setup) + width, SYMBOL)
        require(raw[:-width] == permission_setup, f"{path}: {name} pointer argument setup differs")
        require(call_target(raw, start, len(permission_setup), isa) == entry,
                f"{path}: {name} does not call the verified KZG cell-index entry")
        bindings[name] = {"entry_address": symbols[name], "call_offset": site,
                          "setup_sha256": BINDER.sha256(permission_setup)}
    return bindings


def inspect(path, platform, isa, nm, expected, expected_suffix):
    _, size, machine = TARGETS[isa]
    if platform == "linux":
        extended = {"check": (size, size + len(expected_suffix))} if expected_suffix else {}
        address, code = read_images(path, nm, machine, 0, 0, {"check": (SYMBOL, "t")},
                                    extended=extended)["check"]
    else:
        reader = BINDER.macho_code if platform == "macos" else BINDER.pe_code
        address, code = reader(path, isa, size, nm, leaf=SYMBOL)
    require(code[:size] == expected, f"{path}: linked KZG cell-index instructions differ from Lean")
    require(code[size:] == expected_suffix, f"{path}: KZG cell-index fetch suffix differs from Lean")
    return {"entry_address": address, "instruction_sha256": BINDER.sha256(code[:size]),
            "fetch_suffix_hex": code[size:].hex(), "callers": call_bindings(path, platform, isa, nm, address)}


def check(build, nm="llvm-nm", root=ROOT, retain=None):
    source = (root / IMAGE).read_text()
    suffix_row = re.search(r"def fetchSuffix : Array UInt8 := #\[0x([0-9a-f]{2}), 0x([0-9a-f]{2})\]", source)
    require(suffix_row is not None, "missing RV64 fetch suffix in Lean")
    report = {}
    with TemporaryDirectory() as temporary:
        for isa, (namespace, size, _) in TARGETS.items():
            expected = recorded(source, namespace, size)
            suffix = bytes.fromhex("".join(suffix_row.groups())) if isa == "riscv64" else b""
            supported = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for platform in supported:
                for fast in (False, True) if isa != "riscv64" else (False,):
                    tag = "-sha" if fast else ""
                    folder = build / f"{platform}-{isa}"
                    profile = f"{platform}-{isa}{tag}"
                    member_name = "bls12381x.o" if fast and isa == "x86_64" else "bls12381.o"
                    object_path = folder / member_name
                    archive_path = folder / f"libasm-crypto{tag}.a"
                    member, archive = object_path.read_bytes(), archive_path.read_bytes()
                    require(subprocess.check_output(["llvm-ar", "p", archive_path, member_name]) == member, f"{profile}: archive member differs")
                    export = ("_" if platform == "macos" else "") + CALLERS[0]
                    index = BINDER.archive_binding(platform, archive, member, export.encode(), member_name)
                    probe = Path(temporary) / profile
                    relink(isa, platform, archive_path, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    linked = inspect(probe, platform, isa, nm, expected, suffix)
                    row = {"archive_sha256": BINDER.sha256(archive), "object_sha256": BINDER.sha256(member),
                           "archive_member_offset": index, "relink_sha256": BINDER.sha256(probe.read_bytes()),
                           "relink": linked}
                    if platform != "macos":
                        runner = folder / (f"runner{tag}" + (".exe" if platform == "windows" else ""))
                        row["runner"] = inspect(runner, platform, isa, nm, expected, suffix)
                        row["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                    report[profile] = row
                    if retain is not None:
                        destination = retain / profile
                        destination.mkdir(parents=True, exist_ok=True)
                        shutil.copyfile(probe, destination / "linked-image")
                        shutil.copyfile(archive_path, destination / archive_path.name)
                        shutil.copyfile(object_path, destination / member_name)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--retain", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, retain=args.retain), indent=2, sort_keys=True))
