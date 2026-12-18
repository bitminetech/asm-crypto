#!/usr/bin/env python3
"""Bind simple SWU, its Montgomery constants and callees on all seven targets."""
import argparse
import json
from pathlib import Path
import struct
import sys
import subprocess
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_fp2_add_standard_linked_images as add
import check_bls_fp_add_linked_images as scalar
import check_bls_swu_g_linked_images as curve
import check_bls_fp2_inverse_linked_images as inverse
from check_bls_g2_uncompress_linked_images import branch_target
import check_bls_fp2_mul_standard_linked_images as mul
import check_bls_fp2_square_standard_linked_images as square
import check_bls_fp2_neg_standard_linked_images as neg
import check_bls_fp2_sgn0_linked_images as sign
import check_bls_fp2_sqrt_linked_images as sqrt
from check_bls_fp_mul_linked_images import P, EXPORTED
from check_arm64_artifacts import require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_bls_fp_pow_linked_images import ONE, ONE_OFFSET, RV_ABSOLUTE_CALL, data_at, local_symbols
from check_bls_fp_sub_linked_images import chunks, relocs_at, signed
from check_kzg_fr_inverse_linked_images import call_target, find_local

ROOT = Path(__file__).resolve().parents[2]
IMAGE = Path("lean/Models/BlsSimpleSwuImage.lean")
ENTRY = "crypto_bls_simple_swu"
EXPORT = "crypto_bls_expand_message_xmd"
SIZES = curve.PARENTS[ENTRY][1]
CHILDREN = (square, mul, add, inverse, neg, scalar, curve, sqrt, sign)
CALL_ORDER = tuple(child.LEAF for child in (
    square, mul, square, add, mul, inverse, mul, neg, inverse, mul, inverse, scalar, mul,
    curve, sqrt, mul, curve, sqrt, sign, sign, neg))
TABLE = curve.TABLE + b"".join(((n << 384) % P).to_bytes(48, "little") for n in (-2, -1))
RETURN_SUFFIX = bytes.fromhex("1300")
RV_BRANCHES = {
    0x92: "R_RISCV_BRANCH", 0xC2: "R_RISCV_RVC_JUMP", 0x152: "R_RISCV_RVC_BRANCH",
    0x17A: "R_RISCV_RVC_BRANCH", 0x1B4: "R_RISCV_BRANCH",
}


def literal_references(code, entry, isa):
    references = []
    pc = entry
    for index, instruction in enumerate(code):
        word = int.from_bytes(instruction, "little")
        prefix = instruction[:3]
        if isa == "x86_64" and prefix in (b"\x4c\x8d\x25", b"\x48\x8d\x15"):
            displacement, = struct.unpack_from("<i", instruction, 3)
            references.append((pc - entry, pc + len(instruction) + displacement, prefix[-1] == 0x15))
        elif isa == "arm64" and word & 0x9F00001F in (0x10000015, 0x10000009):
            one = word & 0x1F == 9
            require(not one or code[index + 1] == bytes.fromhex("29e10091"), "incorrect ARM64 Montgomery-one offset")
            delta = signed(((word >> 5 & 0x7FFFF) << 2) | (word >> 29 & 3), 21)
            references.append((pc - entry, pc + delta, one))
        elif isa == "riscv64" and len(instruction) == 4 and word & 0xFFF in (0x997, 0x617):
            one = word & 0xFFF == 0x617
            addi = int.from_bytes(code[index + 1], "little")
            require(addi & 0xFFFFF == (0x60613 if one else 0x98993), "incorrect RISC-V literal ADDI")
            require(not one or code[index + 2] == bytes.fromhex("13068603"), "incorrect RISC-V Montgomery-one offset")
            delta = signed(word >> 12, 20) * 4096 + signed(addi >> 20, 12)
            references.append((pc - entry, pc + delta, one))
        pc += len(instruction)
    require([one for _, _, one in references] == [False, True], "unexpected SWU literal references")
    return references


def inspect(path, platform, isa, reports, nm, objdump):
    size = SIZES[isa]
    entry = find_local(path, ENTRY, nm, size if platform == "linux" else None)
    code = chunks(path, entry, data_at(path, platform, isa, entry, size), isa, objdump)
    destinations = {}
    for child in CHILDREN:
        size = scalar.LAYOUT[isa][1] if child is scalar else (child.SIZE if child is add else child.SIZES)[isa]
        address = find_local(path, child.LEAF, nm, size if platform == "linux" else None)
        raw = data_at(path, platform, isa, address, size)
        require(BINDER.sha256(raw) == reports[child.LEAF]["code_sha256"], f"{path}: wrong {child.LEAF} implementation")
        if child is scalar:
            _, modulus = scalar.modulus_addresses(chunks(path, address, raw, isa, objdump), address, isa)
            require(modulus - address == reports[child.LEAF]["modulus_delta"] and
                    data_at(path, platform, isa, modulus, 48) == scalar.CONSTANT, f"{path}: scalar add modulus differs")
        destinations[child.LEAF] = address
    edges = calls(code, entry, isa)
    require([target for _, target in edges] == [destinations[name] for name in CALL_ORDER], f"{path}: incorrect SWU calls")
    literals = literal_references(code, entry, isa)
    for _, address, one in literals:
        offset = ONE_OFFSET if one and isa != "x86_64" else 0
        require(data_at(path, platform, isa, address + offset, 48 if one else len(TABLE)) == (ONE if one else TABLE),
                f"{path}: incorrect Montgomery constant")
    if isa == "riscv64":
        require(data_at(path, platform, isa, entry + SIZES[isa], 2) == RETURN_SUFFIX,
                f"{path}: wrong return fetch suffix")
    return code, [site for site, _ in edges], [address - entry for address in destinations.values()], [
        (site, address - entry, one) for site, address, one in literals
    ]


def verify_riscv(obj, raw, linked, start, sites, literals, relocs, symbols, text,
                 *, branches=RV_BRANCHES, targets_by_site=CALL_ORDER):
    source_sites = [site + 4 * index for index, site in enumerate(sites)]
    def relaxed(site):
        return site - 4 * sum(call < site for call in source_sites)

    expected = list(branches.items())
    patched = bytearray(linked)
    targets = {(offset, kind): name for offset, kind, name in relocs}
    for site, _, one in literals:
        source = site + 4 * sum(call < site for call in sites)
        expected.extend(((source, "R_RISCV_PCREL_HI20"), (source, "R_RISCV_RELAX"),
                         (source + 4, "R_RISCV_PCREL_LO12_I"), (source + 4, "R_RISCV_RELAX")))
        address = symbols[targets[(source, "R_RISCV_PCREL_HI20")]] + (ONE_OFFSET if one else 0)
        require(symbols[targets[(source + 4, "R_RISCV_PCREL_LO12_I")]] == start + source and
                text[address:address + (48 if one else len(TABLE))] == (ONE if one else TABLE), f"{obj}: incorrect constant relocation")
        patched[site:site + 8] = bytes.fromhex("1706000013060600" if one else "9709000093890900")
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
    code, sites, _, literals = model
    size = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    start = find_local(obj, ENTRY, nm, size if platform == "linux" else None)
    section = "__text" if platform == "macos" else ".text"
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[start:start + size]
    linked = b"".join(code)
    relocs = relocs_at(obj, start, size, section, objdump)
    symbols = local_symbols(obj, nm)
    if isa == "riscv64":
        verify_riscv(obj, raw, linked, start, sites, literals, relocs, symbols, text)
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
    for site, delta, one in literals:
        address = start + delta
        literal = address + (ONE_OFFSET if one and isa == "arm64" else 0)
        require(text[literal:literal + (48 if one else len(TABLE))] == (ONE if one else TABLE), f"{obj}: wrong literal bytes")
        if platform == "macos" and isa == "x86_64":
            name = "_" + EXPORTED
            expected.append((site + 3, "X86_64_RELOC_SIGNED", name))
            struct.pack_into("<i", patched, site + 3, address - symbols[name])
    require(sorted(relocs) == sorted(expected), f"{obj}: unexpected relocations")
    require(patched == raw, f"{obj}: bytes differ outside checked relocations")


def image_source(models):
    result = ["import Models.BlsSwuGImage", "", "namespace Crypto.BlsSimpleSwu"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86Sha"), ("riscv64", "riscv")):
        code, sites, destinations, literals = models[isa]
        result.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for name, delta in zip(("Square", "Mul", "Add", "Inverse", "Neg", "Scalar", "Curve", "Sqrt", "Sign"), destinations, strict=True):
            result.append(f"def {prefix}{name}Delta : Int := {delta}")
        result.extend((f"def {prefix}OneDelta : Nat := {literals[1][1] + (0 if isa.split('-')[0] == 'x86_64' else ONE_OFFSET)}",
                       f"def {prefix}TableDelta : Nat := {literals[0][1]}",
                       f"def {prefix}Instructions := Crypto.BlsSwuG.{prefix}SwuParentInstructions"))
    result.append("def riscvReturnFetchSuffix : Array UInt8 := #[" + ", ".join(map(str, RETURN_SUFFIX)) + "]")
    return "\n".join(result + ["", "end Crypto.BlsSimpleSwu", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    require(Path(build).resolve() == (root / "build").resolve(), "must bind candidate build")

    def child(module):
        script = root / "tests/runner" / (module.__name__ + ".py")
        command = [sys.executable, "-I", str(script)]
        if module is not add:
            command.extend(["--build", str(build)])
        data = json.loads(subprocess.check_output(command, text=True))
        if module is neg:
            fast = json.loads(subprocess.check_output([*command, "--accelerated"], text=True))
            data.update({key + "-sha": value for key, value in fast.items()})
        if module is scalar:
            # The selected accelerated build must contain the identical scalar routine and modulus.
            data.update({key + "-sha": value for key, value in data.items() if key != "linux-riscv64"})
        if module is add:
            for report in data.values():
                report["code_sha256"] = report["wrapper_sha256"]
        return module.LEAF, data

    with ThreadPoolExecutor(max_workers=3) as workers:
        reports = dict(workers.map(child, CHILDREN))
    expected = {f"{os_name}-{isa}" for isa in SIZES for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos"))}
    expected |= {key + "-sha" for key in expected if key != "linux-riscv64"}
    for name, report in reports.items():
        require(set(report) == expected, f"{name}: expected all 13 profiles")
    def inspect_isa(isa):
        results, models = {}, {}
        with TemporaryDirectory(prefix="bls-simple-swu-linked-") as scratch:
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
                    parent = children[curve.LEAF]["parents"][ENTRY]
                    require(BINDER.sha256(b"".join(wrapper[0])) == parent["code_sha256"] and
                            [wrapper[1][13], wrapper[1][16]] == parent["call_sites"],
                            f"{target}: SWU polynomial caller image differs")
                    key = isa + ("-adx" if isa == "x86_64" and fast_profile else "")
                    require(models.setdefault(key, wrapper) == wrapper, f"{target}: different simple SWU image")
                    verify_object(obj, platform, isa, wrapper, nm, objdump)
                    code, sites, destinations, literals = wrapper
                    receipt = {"archive_member_entry": index, "archive_sha256": BINDER.sha256(library),
                               "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                               "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                               "callee_deltas": destinations, "literal_sites": literals,
                               "scalar_modulus_delta": children[scalar.LEAF]["modulus_delta"],
                               "callee_code_sha256": {name: value["code_sha256"] for name, value in children.items()}}
                    if isa == "riscv64":
                        receipt["return_fetch_suffix"] = RETURN_SUFFIX.hex()
                    if platform != "macos":
                        runner = folder / (("runner-sha" if fast_profile else "runner") + (".exe" if platform == "windows" else ""))
                        require(inspect(runner, platform, isa, children, nm, objdump) == wrapper, f"{target}: runner differs")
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
        require((root / IMAGE).read_text() == source, "simple SWU image differs")
    else:
        generate.write_text(source)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
