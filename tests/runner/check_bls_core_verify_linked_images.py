#!/usr/bin/env python3
"""Bind core verification, its five ordered calls, constants and incoming edge on all seven targets."""
import argparse
import json
from pathlib import Path
import struct
import sys
import subprocess
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_pairing_check_linked_images as pairing
import check_bls_key_validate_point_linked_images as validate
import check_bls_hash_to_g2_point_linked_images as hash_point
import check_bls_g2_uncompress_linked_images as uncompress
import check_bls_g2_in_subgroup_linked_images as subgroup
import check_bls_g1_neg_linked_images as negate
from check_bls_aggregate_linked_images import branch_target
from check_bls_sk_to_pk_linked_images import GENERATOR, public_entry
from check_bls_sign_linked_images import DST
from check_bls_fp_mul_linked_images import EXPORTED
from check_p256_point_affine_linked_images import literal_address
from check_arm64_artifacts import require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_bls_fp_pow_linked_images import ONE, ONE_OFFSET, RV_ABSOLUTE_CALL, data_at, local_symbols
from check_bls_fp_sub_linked_images import chunks, relocs_at
from check_kzg_fr_inverse_linked_images import call_target, find_local

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_core_verify"
SIZES = {"x86_64": 0x1c0, "arm64": 0x128, "riscv64": 0xec}
PARENT = EXPORT = "crypto_bls_verify"
PARENT_SIZE = {"x86_64": 0x4e, "arm64": 0x7c, "riscv64": 0x72}
SUFFIX = bytes.fromhex("1300")
LITERAL = {
    "x86_64": ((0x85, bytes.fromhex("488d35")), (0xa8, bytes.fromhex("4c8d3d")),
               (0x15e, bytes.fromhex("488d0d"))),
    "arm64": ((0x7c, 1), (0x90, 9), (0xcc, 11)),
    "riscv64": ((0x60, 11), (0x76, 5), (0x98, 29)),
}
CALLEES = {uncompress.ENTRY: uncompress, subgroup.LEAF: subgroup, validate.LEAF: validate,
           negate.G1: negate,
           hash_point.ENTRY: hash_point, pairing.LEAF: pairing}
CHILDREN = {name: module.SIZES if module is not negate else {k: v[2] for k, v in negate.LAYOUT.items()}
            for name, module in CALLEES.items()}


def literal(isa, site):
    if site == LITERAL[isa][0][0]:
        return 0, DST
    if site == LITERAL[isa][1][0]:
        return 0, GENERATOR
    return (0 if isa == "x86_64" else ONE_OFFSET), ONE


def inspect(path, platform, isa, reports, nm, objdump):
    size = SIZES[isa]
    entry = find_local(path, LEAF, nm, size if platform == "linux" else None)
    raw = data_at(path, platform, isa, entry, size)
    code = chunks(path, entry, raw, isa, objdump)
    destinations = {}
    for child, sizes in CHILDREN.items():
        extent = sizes[isa]
        address = (public_entry(path, platform, nm, extent, child) if child == negate.G1 else
                   find_local(path, child, nm, extent if platform == "linux" else None))
        body = data_at(path, platform, isa, address, extent)
        require(BINDER.sha256(body) == reports[child]["code_sha256"], f"{path}: wrong {child}")
        destinations[child] = address
    edges = calls(code, entry, isa)
    require([target for _, target in edges] == [destinations[name] for name in tuple(CALLEES)],
            f"{path}: incorrect ordered core verification calls")
    literals = []
    for site, reg in LITERAL[isa]:
        address = literal_address(isa, raw, entry, site, reg)
        offset, value = literal(isa, site)
        if offset:
            if isa == "arm64":
                begin, add = 4, "6be10091"
            else:
                begin, add = 8, "938e8e03"
            require(raw[site+begin:site+begin+4] == bytes.fromhex(add), f"{path}: wrong constant offset")
        require(data_at(path, platform, isa, address + offset, len(value)) == value, f"{path}: wrong literal")
        literals.append((site, address - entry))
    if isa == "riscv64":
        require(data_at(path, platform, isa, entry + size, 2) == SUFFIX,
                f"{path}: wrong return fetch suffix")
    parent = public_entry(path, platform, nm, PARENT_SIZE[isa], PARENT)
    incoming = chunks(path, parent, data_at(path, platform, isa, parent, PARENT_SIZE[isa]), isa, objdump)
    sites = [site for site, target in calls(incoming, parent, isa) if target == entry]
    require(len(sites) == 1, f"{path}: expected one core verification call")
    return (code, [site for site, _ in edges], [address - entry for address in destinations.values()],
            literals, parent - entry, sites[0])


def verify_riscv(obj, raw, linked, start, sites, literals, relocs, symbols, text,
                 *, branches, targets_by_site):
    source_sites = [site + 4 * index for index, site in enumerate(sites)]
    def relaxed(site):
        return site - 4 * sum(call < site for call in source_sites)

    expected = list(branches.items())
    patched = bytearray(linked)
    targets = {(offset, kind): name for offset, kind, name in relocs}
    for site, _ in literals:
        source = site + 4 * sum(call < site for call in sites)
        expected.extend(((source, "R_RISCV_PCREL_HI20"), (source, "R_RISCV_RELAX"),
                         (source + 4, "R_RISCV_PCREL_LO12_I"), (source + 4, "R_RISCV_RELAX")))
        offset, value = literal("riscv64", site)
        address = symbols[targets[(source, "R_RISCV_PCREL_HI20")]] + offset
        require(symbols[targets[(source + 4, "R_RISCV_PCREL_LO12_I")]] == start + source and
                text[address:address + len(value)] == value, f"{obj}: incorrect constant relocation")
        reg = dict(LITERAL["riscv64"])[site]
        patched[site:site + 8] = struct.pack("<II", (reg << 7) | 0x17, (reg << 15) | (reg << 7) | 0x13)
    for offset, kind in branches.items():
        site = relaxed(offset)
        target, width, mask = branch_target(linked, site, kind)
        require(target == relaxed(symbols[targets[(offset, kind)]] - start), f"{obj}: incorrect local branch")
        word = int.from_bytes(linked[site:site + width], "little")
        patched[site:site + width] = (word & ~mask).to_bytes(width, "little")
    for source, site, target in reversed(list(zip(source_sites, sites, targets_by_site, strict=True))):
        expected.extend(((source, "R_RISCV_CALL_PLT"), (source, "R_RISCV_RELAX")))
        require(targets[(source, "R_RISCV_CALL_PLT")] == target, f"{obj}: incorrect callable relocation")
        patched[site:site + 4] = RV_ABSOLUTE_CALL
    require(sorted(targets) == sorted(expected) and len(targets) == len(relocs) and
            all(name == "*ABS*" for _, kind, name in relocs if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected RISC-V relocations")
    require(patched == raw, f"{obj}: RISC-V instructions differ outside checked relocations")


def verify_object(obj, platform, isa, model, nm, objdump):
    code, sites, _, literals, _, _ = model
    size = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    start = find_local(obj, LEAF, nm, size if platform == "linux" else None)
    section = "__text" if platform == "macos" else ".text"
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[start:start + size]
    linked = b"".join(code)
    relocs = relocs_at(obj, start, size, section, objdump)
    symbols = local_symbols(obj, nm)
    if isa == "riscv64":
        verify_riscv(obj, raw, linked, start, sites, literals, relocs, symbols, text,
                     branches={0x38: "R_RISCV_RVC_BRANCH", 0x4a: "R_RISCV_BRANCH",
                               0x5c: "R_RISCV_RVC_BRANCH", 0x88: "R_RISCV_RVC_BRANCH"},
                     targets_by_site=tuple(CALLEES))
        return
    patched = bytearray(linked)
    expected = []
    call_kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                 ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                 ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((platform, isa))
    for site, target in zip(sites, tuple(CALLEES), strict=True):
        if platform == "linux" and target == negate.G1:
            if isa == "x86_64":
                expected.append((site + 1, "R_X86_64_PLT32", target + "-0x4"))
                patched[site:site + 5] = bytes.fromhex("e800000000")
            else:
                expected.append((site, "R_AARCH64_CALL26", target))
                patched[site:site + 4] = bytes.fromhex("00000094")
        elif call_kind:
            expected.append((site + (isa == "x86_64"), call_kind,
                             "_" + target if platform == "macos" and target == negate.G1 else target))
            placeholder = bytes.fromhex("e800000000" if isa == "x86_64" else "00000094")
            patched[site:site + len(placeholder)] = placeholder
        else:
            name = ("_" if platform == "macos" and "_" + target in symbols else "") + target
            require(call_target(raw, start, site, isa) == symbols[name], f"{obj}: incorrect resolved call target")
    for site, delta in literals:
        address = start + delta
        offset, value = literal(isa, site)
        require(text[address + offset:address + offset + len(value)] == value, f"{obj}: wrong literal bytes")
        if platform == "macos" and isa == "x86_64":
            name = "_" + EXPORTED
            expected.append((site + 3, "X86_64_RELOC_SIGNED", name))
            struct.pack_into("<i", patched, site + 3, address - symbols[name])
    require(sorted(relocs) == sorted(expected), f"{obj}: unexpected relocations")
    require(patched == raw, f"{obj}: bytes differ outside checked relocations")


def image_source(models):
    namespace = "Crypto.BlsCoreVerify.Image"
    result = ["namespace " + namespace]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas, literals, parent, call = models[isa]
        result.extend(("", f"def {prefix}Calls : List Nat := {sites}",
                       f"def {prefix}ParentDelta : Int := {parent}", f"def {prefix}ParentCall : Nat := {call}"))
        for label, delta in zip(("Uncompress", "Subgroup", "Validate", "Neg", "Hash", "Pairing"), deltas, strict=True):
            result.append(f"def {prefix}{label}Delta : Int := {delta}")
        result.append(f"def {prefix}DstDelta : Int := {literals[0][1]}")
        result.append(f"def {prefix}GeneratorDelta : Int := {literals[1][1]}")
        offset = literals[2][1] + (0 if isa.startswith("x86") else ONE_OFFSET)
        result.append(f"def {prefix}OneDelta : Int := {offset}")
        if isa == "riscv64":
            result.append(f"def riscvReturnFetchSuffix : Array UInt8 := #{list(SUFFIX)}")
        result.append(f"def {prefix}Instructions : List (Array UInt8) := [")
        result.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]," for row in code)
        result.append("]")
    return "\n".join(result + ["", "end " + namespace, ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    require(Path(build).resolve() == (root / "build").resolve(), "must bind candidate build")

    def child(name):
        # Each child binder temporarily selects an archive inventory. Isolate
        # those module globals while inspecting the three ISA families.
        command = """import json, sys
from pathlib import Path
sys.path.insert(0, str(Path(sys.argv[1]) / 'tests/runner'))
import check_bls_core_verify_linked_images as point
module = point.CALLEES[sys.argv[2]]
args = Path(sys.argv[3]), sys.argv[4], Path(sys.argv[1])
options = dict(zip(('objdump','lld','lld_link','ld64'), sys.argv[5:], strict=True))
report = module.check(*args, **({} if module in (point.subgroup, point.validate) else options))
if module is point.validate:
    for record in report.values():
        record["code_sha256"] = record["wrapper_sha256"]
if module is point.negate:
    for record in report.values():
        record["code_sha256"] = record["instruction_sha256"]
print(json.dumps(report))
"""
        data = subprocess.check_output([sys.executable, "-IB", "-c", command, str(root), name,
                                        str(build), nm, objdump, lld, lld_link, ld64], text=True)
        return name, json.loads(data)

    with ThreadPoolExecutor(max_workers=3) as workers:
        reports = dict(workers.map(child, CHILDREN))
    expected = {f"{os_name}-{isa}" for isa in SIZES for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos"))}
    expected |= {key + "-sha" for key in expected if key != "linux-riscv64"}
    for name, report in reports.items():
        require(set(report) == expected, f"{name}: expected all 13 profiles")
    results, models = {}, {}
    with TemporaryDirectory(prefix="core-verify-point-linked-") as scratch:
        def bind(isa):
            models, results = {}, {}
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
                    wrapper = inspect(probe, platform, isa, children, nm, objdump)
                    key = isa + ("-adx" if isa == "x86_64" and fast_profile else "")
                    require(models.setdefault(key, wrapper) == wrapper, f"{target}: different core verification image")
                    verify_object(obj, platform, isa, wrapper, nm, objdump)
                    code, sites, destinations, literals, parent, call = wrapper
                    receipt = {"archive_member_entry": index, "archive_sha256": BINDER.sha256(library),
                               "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                               "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                               "callee_deltas": destinations, "literal_sites": literals,
                               "parent_delta": parent, "parent_site": call,
                               "callee_code_sha256": {name: value["code_sha256"] for name, value in children.items()}}
                    if isa == "riscv64":
                        receipt["return_fetch_suffix"] = SUFFIX.hex()
                    if platform != "macos":
                        runner = folder / (("runner-sha" if fast_profile else "runner") + (".exe" if platform == "windows" else ""))
                        require(inspect(runner, platform, isa, children, nm, objdump) == wrapper, f"{target}: runner differs")
                        receipt["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                    results[target] = receipt
            return results, models

        with ThreadPoolExecutor(max_workers=3) as workers:
            for entries, images in workers.map(bind, SIZES):
                results.update(entries)
                models.update(images)
    require(set(results) == expected, "wrapper profile set differs")
    source = image_source(models)
    model = root / "lean/Models" / "BlsCoreVerifyImage.lean"
    if generate is not None:
        generate.write_text(source)
    else:
        require(model.read_text() == source, f"core verification model differs")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), sort_keys=True))
