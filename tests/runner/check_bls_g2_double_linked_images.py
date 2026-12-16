#!/usr/bin/env python3
"""Bind the native G2 doubling entry, qualified children, and production callers."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_bls_fp2_add_standard_linked_images as add
import check_bls_fp2_sub_standard_linked_images as sub
import check_bls_fp2_square_standard_linked_images as square
import check_bls_fp2_mul_standard_linked_images as mul
import check_bls_fp_mul_linked_images as fp_mul
import check_bls_fp_pow_linked_images as power
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at
from check_bls_psi_linked_images import compressed_branch_target
from check_kzg_fr_inverse_linked_images import find_local, rv_local_target

LEAF = "crypto_bls_g2_double"
IMAGE = Path("lean/Models/BlsG2DoubleImage.lean")
SIZES = {"arm64": 812, "x86_64": 1700, "riscv64": 466}
CHILDREN = ((add, "Add", add.SIZE), (sub, "Sub", sub.SIZE),
            (square, "Square", square.SIZES), (mul, "Mul", mul.SIZES))
NAMES = {child: child.LEAF for child, _, _ in CHILDREN}
CALLS = (square, square, square, add, square, sub, sub, add, add, add, square,
         sub, sub, sub, mul, add, add, add, sub, add, mul)
CALLERS = {
    "crypto_bls_g2_add": {"arm64": 1268, "x86_64": 1883, "riscv64": 720},
    "crypto_bls_g2_mul": {"arm64": 576, "x86_64": 1105, "riscv64": 290},
    "crypto_bls_clear_cofactor": {"arm64": 244, "x86_64": 310, "riscv64": 220},
}
SUFFIX = bytes.fromhex("0100")


def inspect(path, os_name, isa, checked, nm, objdump):
    address, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = chunks(path, address, raw, isa, objdump)
    addresses = {}
    for child, _, lengths in CHILDREN:
        entry, data = region(os_name, path, isa, NAMES[child], lengths[isa], nm)
        key = "wrapper_sha256" if child in (add, sub) else "code_sha256"
        require(BINDER.sha256(data) == checked[child][key], f"{path}: {NAMES[child]} differs")
        addresses[child] = entry
    outgoing = calls(code, address, isa)
    require([target for _, target in outgoing] == [addresses[child] for child in CALLS],
            f"{path}: ordered G2 doubling field operations differ")
    suffix = b""
    if isa == "riscv64":
        suffix = elf_executable_bytes(path, address + SIZES[isa], 2)
        require(suffix == SUFFIX, f"{path}: G2 doubling return fetch suffix differs")
    parents = {}
    for name, sizes in CALLERS.items():
        base, data = region(os_name, path, isa, name, sizes[isa], nm)
        instructions = chunks(path, base, data, isa, objdump)
        incoming = [site for site, target in calls(instructions, base, isa) if target == address]
        require(len(incoming) == 1, f"{path}: {name} must call G2 doubling exactly once")
        parents[name] = (base - address, incoming[0], BINDER.sha256(data))
    return code, [site for site, _ in outgoing], [addresses[c] - address for c, _, _ in CHILDREN], parents, suffix


def verify_riscv_object(obj, start, raw, model, symbols, relocs):
    code, sites, _, _, _ = model
    linked = b"".join(code)
    patched = bytearray(linked)
    source_calls = [site + 4 * i for i, site in enumerate(sites)]
    targets = {(offset, kind): name for offset, kind, name in relocs}
    require(len(targets) == len(relocs), f"{obj}: duplicate RV64 relocations")
    expected = set()
    for site, child in zip(source_calls, CALLS, strict=True):
        require(targets.get((site, "R_RISCV_CALL_PLT")) == NAMES[child], f"{obj}: incorrect child relocation")
        expected.update(((site, "R_RISCV_CALL_PLT"), (site, "R_RISCV_RELAX")))
        require(raw[site:site + 8] == power.RV_ABSOLUTE_CALL, f"{obj}: wrong call placeholder")
    local_kinds = {"R_RISCV_BRANCH", "R_RISCV_RVC_BRANCH", "R_RISCV_RVC_JUMP"}
    for source, kind, name in relocs:
        if kind not in local_kinds:
            continue
        offset = source - 4 * sum(site < source for site in source_calls)
        if kind == "R_RISCV_RVC_BRANCH":
            target, width, mask = compressed_branch_target(linked, offset)
        else:
            target, width, mask = rv_local_target(linked, offset, kind)
        source_target = target + 4 * sum(site < target for site in sites)
        require(0 <= target < len(linked) and symbols.get(name) == start + source_target,
                f"{obj}: wrong loop or final status target")
        original = int.from_bytes(linked[offset:offset + width], "little")
        placeholder = (original & ~mask).to_bytes(width, "little")
        require(raw[source:source + width] == placeholder, f"{obj}: wrong local branch placeholder")
        expected.add((source, kind))
        patched[offset:offset + width] = placeholder
    require(set(targets) == expected and all(name == "*ABS*" for _, kind, name in relocs if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected RISC-V relocations")
    for site in reversed(sites):
        patched[site:site + 4] = power.RV_ABSOLUTE_CALL
    require(patched == raw, f"{obj}: bytes differ outside approved RISC-V relocations")


def verify_object(obj, os_name, isa, model, nm, objdump):
    code, outgoing, _, _, _ = model
    size = SIZES[isa] + (4 * len(CALLS) if isa == "riscv64" else 0)
    start = find_local(obj, LEAF, nm, size if os_name == "linux" else None)
    section = "__text" if os_name == "macos" else ".text"
    data = bytes(BINDER.object_text(objdump, obj, section))
    raw = data[start:start + size]
    relocs = relocs_at(obj, start, size, section, objdump)
    if isa == "riscv64":
        verify_riscv_object(obj, start, raw, model, power.local_symbols(obj, nm), relocs)
        return
    patched = bytearray(b"".join(code))
    expected = []
    kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
            ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
            ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
    for offset, child in zip(outgoing, CALLS, strict=True):
        if kind:
            expected.append((offset + (isa == "x86_64"), kind, NAMES[child]))
            patched[offset:offset + (5 if isa == "x86_64" else 4)] = (
                b"\xe8\x00\x00\x00\x00" if isa == "x86_64" else b"\x00\x00\x00\x94")
        else:
            child_address = find_local(obj, NAMES[child], nm)
            require(calls([raw[offset:offset + (5 if isa == "x86_64" else 4)]], start + offset, isa)
                    == [(0, child_address)], f"{obj}: wrong child address")
    require(sorted(relocs) == sorted(expected) and patched == raw, f"{obj}: object provenance differs")


def image_source(models):
    lines = ["namespace Crypto.BlsG2Double"]
    for profile, prefix in (("arm64", "arm64"), ("x86_64", "x86"),
                            ("x86_64-sha", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas, callers, suffix = models[profile]
        lines += ["", f"def {prefix}Calls : List Nat := {sites}"]
        for (_, name, _), delta in zip(CHILDREN, deltas, strict=True):
            lines.append(f"def {prefix}{name}Delta : Int := {delta}")
        for caller, (delta, site, digest) in callers.items():
            name = "".join(word.capitalize() for word in caller.removeprefix("crypto_bls_").split("_"))
            lines.extend((f"def {prefix}{name}CallerDelta : Int := {delta}",
                          f"def {prefix}{name}CallerSite : Nat := {site}",
                          f'def {prefix}{name}CallerSHA256 : String := "{digest}"'))
        if suffix:
            literal = ", ".join(f"0x{byte:02x}" for byte in suffix)
            lines.append(f"def {prefix}ReturnFetchSuffix : Array UInt8 := #[{literal}]")
        lines += [f"def {prefix}Instructions : List (Array UInt8) := [",
                  ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]" for row in code), "]"]
    return "\n".join(lines + ["", "end Crypto.BlsG2Double", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    options = dict(objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    child_reports = {child: child.check(build, nm, root, **options) for child, _, _ in CHILDREN}
    profiles = tuple(child_reports[square])
    require(len(profiles) == 13 and all(set(reports) == set(profiles) for reports in child_reports.values()),
            "G2 doubling requires exactly the same thirteen profiles for each linked child")
    reports, models = {}, {}
    with TemporaryDirectory(prefix="bls-g2-double-linked-") as scratch:
        for target in profiles:
            baseline = target.removesuffix("-sha")
            os_name, isa = baseline.split("-", 1)
            accelerated = target != baseline
            profile = "x86_64-sha" if accelerated and isa == "x86_64" else isa
            folder = build / baseline
            member_name = "bls12381x.o" if profile == "x86_64-sha" else fp_mul.MEMBER
            obj = folder / member_name
            archive = folder / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
            member, archived = obj.read_bytes(), archive.read_bytes()
            export = ("_" if os_name == "macos" else "") + fp_mul.EXPORTED
            index = BINDER.archive_binding(os_name, archived, member, export.encode(), member_name)
            probe = Path(scratch) / target
            relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
            children = {child: receipt[target] for child, receipt in child_reports.items()}
            for child, evidence in children.items():
                if child in (add, sub):
                    # The scalar binder may locate a different object in the archive.
                    require(evidence["scalar_binding"]["archive_sha256"] == BINDER.sha256(archived),
                            f"{target}: {NAMES[child]} certifies a different archive")
                else:
                    require(evidence["archive_sha256"] == BINDER.sha256(archived)
                            and evidence["object_sha256"] == BINDER.sha256(member),
                            f"{target}: {NAMES[child]} certifies a different archive member")
            model = inspect(probe, os_name, isa, children, nm, objdump)
            require(models.setdefault(profile, model) == model, f"{target}: linked G2 doubling differs")
            verify_object(obj, os_name, isa, model, nm, objdump)
            code, sites, deltas, callers, suffix = model
            record = {
                "archive_member_entry": index, "archive_sha256": BINDER.sha256(archived),
                "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                "callee_deltas": deltas, "callers": callers, "return_fetch_suffix": suffix.hex(),
                **{NAMES[child]: receipt for child, receipt in children.items()},
            }
            if os_name != "macos":
                runner = folder / (("runner-sha" if accelerated else "runner")
                                   + (".exe" if os_name == "windows" else ""))
                require(inspect(runner, os_name, isa, children, nm, objdump) == model, f"{target}: runner differs")
                runner_hash = BINDER.sha256(runner.read_bytes())
                require(all(children[child]["runner_sha256"] == runner_hash for child in (square, mul)),
                        f"{target}: child receipt binds a different runner")
                record["runner_sha256"] = runner_hash
            reports[target] = record
    source = image_source(models)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / IMAGE).read_text() == source, "G2 doubling checked model differs")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
