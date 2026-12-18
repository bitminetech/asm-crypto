#!/usr/bin/env python3
"""Bind the hash-to-G2 point worker and all eleven child calls on all seven targets."""
import argparse
import json
from pathlib import Path
import sys
import subprocess
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_xmd_linked_images as xmd
import check_bls_fp_from_bytes64_linked_images as field
import check_bls_simple_swu_linked_images as swu
import check_bls_iso_map_g2_linked_images as iso
import check_bls_g2_add_linked_images as add
import check_bls_clear_cofactor_linked_images as clear
from check_arm64_artifacts import require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_bls_fp_pow_linked_images import data_at, local_symbols
from check_bls_fp_sub_linked_images import chunks, relocs_at
from check_kzg_fr_inverse_linked_images import call_target, find_local

ROOT = Path(__file__).resolve().parents[2]
IMAGE = Path("lean/Models/BlsHashToG2PointImage.lean")
ENTRY = "crypto_bls_hash_to_g2_point"
EXPORT = xmd.PUBLIC
SIZES = iso.PARENTS[ENTRY][1]
CHILDREN = (xmd, field, swu, iso, add, clear)
CALL_ORDER = (xmd.WRAPPER, *(field.LEAF,) * 4, swu.ENTRY, swu.ENTRY, iso.LEAF, iso.LEAF, add.LEAF, clear.LEAF)
RETURN_SUFFIX = bytes.fromhex("5971")
RV_BRANCHES = {0xA2: "R_RISCV_RVC_BRANCH", 0xB4: "R_RISCV_RVC_BRANCH"}


def symbol(module):
    return xmd.WRAPPER if module is xmd else swu.ENTRY if module is swu else module.LEAF


def inspect(path, platform, isa, reports, nm, objdump, *, variant="probe"):
    size = SIZES[isa]
    entry = find_local(path, ENTRY, nm, size if platform == "linux" else None)
    code = chunks(path, entry, data_at(path, platform, isa, entry, size), isa, objdump)
    destinations = {}
    for child in CHILDREN:
        name = symbol(child)
        size = xmd.SITES[isa][0] if child is xmd else child.SIZES[isa]
        address = find_local(path, name, nm, size if platform == "linux" else None)
        raw = data_at(path, platform, isa, address, size)
        expected = reports[name]["code_sha256"]
        if child is xmd:
            # Each final link places the external SHA-256 routine independently.
            record = reports[name][variant]
            require(record["entry"] == address,
                    f"{path}: XMD image identity differs")
            expected = BINDER.sha256(bytes.fromhex(record["code"]))
        require(BINDER.sha256(raw) == expected, f"{path}: wrong {name} implementation")
        destinations[name] = address
    edges = calls(code, entry, isa)
    require([target for _, target in edges] == [destinations[name] for name in CALL_ORDER], f"{path}: incorrect hash-to-G2 point calls")
    if isa == "riscv64":
        require(data_at(path, platform, isa, entry + SIZES[isa], 2) == RETURN_SUFFIX,
                f"{path}: wrong return fetch suffix")
    return code, [site for site, _ in edges], [address - entry for address in destinations.values()]


def verify_object(obj, platform, isa, model, nm, objdump):
    code, sites, _ = model
    size = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    start = find_local(obj, ENTRY, nm, size if platform == "linux" else None)
    section = "__text" if platform == "macos" else ".text"
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[start:start + size]
    linked = b"".join(code)
    relocs = relocs_at(obj, start, size, section, objdump)
    symbols = local_symbols(obj, nm)
    if isa == "riscv64":
        swu.verify_riscv(obj, raw, linked, start, sites, [], relocs, symbols, text,
                         branches=RV_BRANCHES, targets_by_site=CALL_ORDER)
        return
    patched = bytearray(linked)
    expected = []
    call_kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                 ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                 ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((platform, isa))
    for site, target in zip(sites, CALL_ORDER, strict=True):
        if call_kind:
            expected.append((site + (isa == "x86_64"), call_kind, target))
            placeholder = bytes.fromhex("e800000000" if isa == "x86_64" else "00000094")
            patched[site:site + len(placeholder)] = placeholder
        else:
            name = ("_" if platform == "macos" and "_" + target in symbols else "") + target
            require(call_target(raw, start, site, isa) == symbols[name], f"{obj}: incorrect resolved call target")
    require(sorted(relocs) == sorted(expected), f"{obj}: unexpected relocations")
    require(patched == raw, f"{obj}: bytes differ outside checked relocations")


def image_source(models):
    result = ["import Models.BlsIsoMapG2Image", "", "namespace Crypto.BlsHashToG2Point"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86Sha"), ("riscv64", "riscv")):
        code, sites, destinations = models[isa]
        result.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for name, delta in zip(("Xmd", "Field", "Swu", "Iso", "Add", "Clear"), destinations, strict=True):
            result.append(f"def {prefix}{name}Delta : Int := {delta}")
        result.append(f"def {prefix}Instructions := Crypto.BlsIsoMapG2.{prefix}PointParentInstructions")
    result.append("def riscvReturnFetchSuffix : Array UInt8 := #[" + ", ".join(map(str, RETURN_SUFFIX)) + "]")
    return "\n".join(result + ["", "end Crypto.BlsHashToG2Point", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    require(Path(build).resolve() == (root / "build").resolve(), "must bind candidate build")

    def child(module):
        script = root / "tests/runner" / (module.__name__ + ".py")
        command = [sys.executable, "-I", str(script)]
        data = json.loads(subprocess.check_output([*command, "--build", str(build)], text=True, cwd=root))
        if module is xmd:
            for report in data.values():
                report["code_sha256"] = BINDER.sha256(bytes.fromhex(report["probe"]["code"]))
        return symbol(module), data

    with ThreadPoolExecutor(max_workers=3) as workers:
        reports = dict(workers.map(child, CHILDREN))
    expected = {f"{os_name}-{isa}" for isa in SIZES for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos"))}
    expected |= {key + "-sha" for key in expected if key != "linux-riscv64"}
    for name, report in reports.items():
        require(set(report) == expected, f"{name}: expected all 13 profiles")
    def inspect_isa(isa):
        results, models = {}, {}
        with TemporaryDirectory(prefix="bls-hash-point-linked-") as scratch:
            for fast_profile in ((False,) if isa == "riscv64" else (False, True)):
                for platform in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
                    target = f"{platform}-{isa}" + ("-sha" if fast_profile else "")
                    folder = Path(build) / f"{platform}-{isa}"
                    member_name = "bls12381x.o" if fast_profile and isa == "x86_64" else "bls12381.o"
                    obj = folder / member_name
                    archive = folder / ("libasm-crypto-sha.a" if fast_profile else "libasm-crypto.a")
                    member, library = obj.read_bytes(), archive.read_bytes()
                    export = ("_" if platform == "macos" else "") + EXPORT
                    require(subprocess.check_output(["llvm-ar", "p", str(archive), member_name]) == member, f"{target}: wrong archive member")
                    index = BINDER.archive_binding(platform, library, member, export.encode(), member_name)
                    probe = Path(scratch) / target
                    relink(isa, platform, archive, probe, export, lld, lld_link, ld64)
                    children = {name: report[target] for name, report in reports.items()}
                    require(children[xmd.WRAPPER]["probe"]["executable_sha256"] == BINDER.sha256(probe.read_bytes()),
                            f"{target}: relinked XMD identity differs")
                    wrapper = inspect(probe, platform, isa, children, nm, objdump)
                    parent = children[iso.LEAF]["parents"][ENTRY]
                    require(BINDER.sha256(b"".join(wrapper[0])) == parent["code_sha256"] and
                            [wrapper[1][7], wrapper[1][8]] == parent["call_sites"],
                            f"{target}: isogeny caller image differs")
                    key = isa + ("-adx" if isa == "x86_64" and fast_profile else "")
                    require(models.setdefault(key, wrapper) == wrapper, f"{target}: different hash-to-G2 point image")
                    verify_object(obj, platform, isa, wrapper, nm, objdump)
                    code, sites, destinations = wrapper
                    receipt = {"archive_member_entry": index, "archive_sha256": BINDER.sha256(library),
                               "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                               "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                               "callee_deltas": destinations,
                               "callee_code_sha256": {name: value["code_sha256"] for name, value in children.items()}}
                    if isa == "riscv64":
                        receipt["return_fetch_suffix"] = RETURN_SUFFIX.hex()
                    if platform != "macos":
                        runner = folder / (("runner-sha" if fast_profile else "runner") + (".exe" if platform == "windows" else ""))
                        require(inspect(runner, platform, isa, children, nm, objdump, variant="runner") == wrapper, f"{target}: runner differs")
                        require(children[xmd.WRAPPER]["runner"]["executable_sha256"] == BINDER.sha256(runner.read_bytes()),
                                f"{target}: runner XMD identity differs")
                        receipt["runner_xmd_sha256"] = BINDER.sha256(bytes.fromhex(children[xmd.WRAPPER]["runner"]["code"]))
                        receipt["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                    results[target] = receipt
        return results, models

    results, models = {}, {}
    with ThreadPoolExecutor(max_workers=3) as workers:
        for records, images in workers.map(inspect_isa, SIZES):
            results.update(records)
            models.update(images)
    require(set(results) == expected, "wrapper profile set differs")
    source = image_source(models)
    if generate is None:
        require((root / IMAGE).read_text() == source, "hash-to-G2 point image differs")
    else:
        generate.write_text(source)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
