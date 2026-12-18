#!/usr/bin/env python3
"""Bind each Miller step, its ordered field calls, constants and incoming edge on all seven targets."""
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
import check_bls_fp2_sub_standard_linked_images as sub
import check_bls_fp2_mul_standard_linked_images as mul
import check_bls_fp2_square_standard_linked_images as square
import check_bls_fp2_neg_standard_linked_images as neg
import check_bls_fp2_mul_fp_standard_linked_images as scale
import check_bls_g2_add_linked_images as group
from check_bls_fp_mul_linked_images import EXPORTED
from check_p256_point_affine_linked_images import literal_address
from check_arm64_artifacts import require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_bls_fp_pow_linked_images import ONE, ONE_OFFSET, RV_ABSOLUTE_CALL, data_at, local_symbols
from check_bls_fp_sub_linked_images import chunks, relocs_at, signed
from check_kzg_fr_inverse_linked_images import call_target, find_local, rv_local_target

ROOT = Path(__file__).resolve().parents[2]
EXPORT = "crypto_bls_g2_decode"
SIZES = {
    "double": {"x86_64": 983, "arm64": 680, "riscv64": 540},
    "add": {"x86_64": 509, "arm64": 412, "riscv64": 330},
}
PARENT = "crypto_bls_miller_loop"
LOOP = {"x86_64": 1300, "arm64": 656, "riscv64": 384}
SUFFIX = {"double": bytes.fromhex("1300"), "add": bytes.fromhex("0000")}
LITERAL = {"x86_64": (326, bytes.fromhex("488d0d")), "arm64": (280, 11), "riscv64": (234, 11)}
CHILDREN = {
    "double": (square, add, mul, sub, scale, neg),
    "add": (square, mul, sub, scale, neg, group),
}
ORDER = {
    "double": (square, square, square, add, add, mul, add, sub, mul, scale, neg, add, mul, mul, scale,
               square, add, square, sub, sub, add, square, add, sub, sub, mul, add, add, add, sub),
    "add": (square, mul, mul, sub, mul, sub, mul, mul, mul, sub, scale, neg, scale, group),
}


def inspect(step, path, platform, isa, reports, nm, objdump):
    size = SIZES[step][isa]
    symbol = "crypto_bls_miller_" + step
    entry = find_local(path, symbol, nm, size if platform == "linux" else None)
    raw = data_at(path, platform, isa, entry, size)
    code = chunks(path, entry, raw, isa, objdump)
    destinations = {}
    for child in CHILDREN[step]:
        extent = (child.SIZE if child in (add, sub) else child.SIZES)[isa]
        address = find_local(path, child.LEAF, nm, extent if platform == "linux" else None)
        body = data_at(path, platform, isa, address, extent)
        require(BINDER.sha256(body) == reports[child.LEAF]["code_sha256"], f"{path}: wrong {child.LEAF}")
        destinations[child.LEAF] = address
    edges = calls(code, entry, isa)
    require([target for _, target in edges] == [destinations[module.LEAF] for module in ORDER[step]],
            f"{path}: incorrect ordered Miller {step} calls")
    literals = []
    if step == "add":
        site, reg = LITERAL[isa]
        address = literal_address(isa, raw, entry, site, reg)
        if isa == "arm64":
            require(raw[site+4:site+8] == bytes.fromhex("6be10091"), f"{path}: incorrect ADR offset")
        if isa == "riscv64":
            require(raw[site+8:site+12] == bytes.fromhex("93858503"), f"{path}: incorrect AUIPC offset")
        value = address + (0 if isa == "x86_64" else ONE_OFFSET)
        require(data_at(path, platform, isa, value, 48) == ONE, f"{path}: wrong Montgomery one")
        literals.append((site, address - entry))
    if isa == "riscv64":
        require(data_at(path, platform, isa, entry + size, 2) == SUFFIX[step],
                f"{path}: wrong return fetch suffix")
    parent = find_local(path, PARENT, nm, LOOP[isa] if platform == "linux" else None)
    incoming = chunks(path, parent, data_at(path, platform, isa, parent, LOOP[isa]), isa, objdump)
    sites = [site for site, target in calls(incoming, parent, isa) if target == entry]
    require(len(sites) == 1, f"{path}: expected one Miller {step} call")
    return (code, [site for site, _ in edges], [address - entry for address in destinations.values()],
            literals, parent - entry, sites[0])


def branch_target(code, site, kind):
    if kind != "R_RISCV_RVC_BRANCH":
        return rv_local_target(code, site, kind)
    word, = struct.unpack_from("<H", code, site)
    require(word & 0xC003 == 0xC001, "expected RISC-V compressed conditional branch")
    delta = ((word >> 12 & 1) << 8) | ((word >> 10 & 3) << 3) | ((word >> 5 & 3) << 6)
    delta |= ((word >> 3 & 3) << 1) | ((word >> 2 & 1) << 5)
    return site + signed(delta, 9), 2, 0x1C7C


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
        address = symbols[targets[(source, "R_RISCV_PCREL_HI20")]] + ONE_OFFSET
        require(symbols[targets[(source + 4, "R_RISCV_PCREL_LO12_I")]] == start + source and
                text[address:address + 48] == ONE, f"{obj}: incorrect constant relocation")
        patched[site:site + 8] = bytes.fromhex("9705000093850500")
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


def verify_object(step, obj, platform, isa, model, nm, objdump):
    code, sites, _, literals, _, _ = model
    size = SIZES[step][isa] + (4 * len(sites) if isa == "riscv64" else 0)
    start = find_local(obj, 'crypto_bls_miller_' + step, nm, size if platform == "linux" else None)
    section = "__text" if platform == "macos" else ".text"
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[start:start + size]
    linked = b"".join(code)
    relocs = relocs_at(obj, start, size, section, objdump)
    symbols = local_symbols(obj, nm)
    if isa == "riscv64":
        verify_riscv(obj, raw, linked, start, sites, literals, relocs, symbols, text,
                     branches={0x144: "R_RISCV_BRANCH"} if step == "double" else {},
                     targets_by_site=[module.LEAF for module in ORDER[step]])
        return
    patched = bytearray(linked)
    expected = []
    call_kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                 ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                 ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((platform, isa))
    for site, target in zip(sites, [module.LEAF for module in ORDER[step]], strict=True):
        if call_kind:
            expected.append((site + (isa == "x86_64"), call_kind, target))
            placeholder = bytes.fromhex("e800000000" if isa == "x86_64" else "00000094")
            patched[site:site + len(placeholder)] = placeholder
        else:
            name = ("_" if platform == "macos" and "_" + target in symbols else "") + target
            require(call_target(raw, start, site, isa) == symbols[name], f"{obj}: incorrect resolved call target")
    for site, delta in literals:
        address = start + delta
        literal = address + (ONE_OFFSET if isa == "arm64" else 0)
        require(text[literal:literal + 48] == ONE, f"{obj}: wrong literal bytes")
        if platform == "macos" and isa == "x86_64":
            name = "_" + EXPORTED
            expected.append((site + 3, "X86_64_RELOC_SIGNED", name))
            struct.pack_into("<i", patched, site + 3, address - symbols[name])
    require(sorted(relocs) == sorted(expected), f"{obj}: unexpected relocations")
    require(patched == raw, f"{obj}: bytes differ outside checked relocations")


def image_source(step, models):
    namespace = "Crypto.BlsMiller" + step.title() + ".Image"
    result = ["namespace " + namespace]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas, literals, parent, call = models[isa]
        result.extend(("", f"def {prefix}Calls : List Nat := {sites}",
                       f"def {prefix}ParentDelta : Int := {parent}", f"def {prefix}ParentCall : Nat := {call}"))
        labels = {add: "Add", sub: "Sub", scale: "Scale", neg: "Neg", group: "G2Add", square: "Square", mul: "Mul"}
        for module, delta in zip(CHILDREN[step], deltas, strict=True):
            result.append(f"def {prefix}{labels[module]}Delta : Int := {delta}")
        if literals:
            offset = literals[0][1] + (0 if isa.startswith("x86") else ONE_OFFSET)
            result.append(f"def {prefix}OneDelta : Int := {offset}")
        if isa == "riscv64":
            result.append(f"def riscvReturnFetchSuffix : Array UInt8 := #{list(SUFFIX[step])}")
        result.append(f"def {prefix}Instructions : List (Array UInt8) := [")
        result.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]," for row in code)
        result.append("]")
    return "\n".join(result + ["", "end " + namespace, ""])


def check(step, build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    require(Path(build).resolve() == (root / "build").resolve(), "must bind candidate build")

    def child(module):
        script = root / "tests/runner" / (module.__name__ + ".py")
        command = [sys.executable, "-I", str(script)]
        if module not in (add, sub):
            command.extend(["--build", str(build)])
        data = json.loads(subprocess.check_output(command, text=True))
        if module is neg:
            fast = json.loads(subprocess.check_output([*command, "--accelerated"], text=True))
            data.update({key + "-sha": value for key, value in fast.items()})
        if module in (add, sub):
            for report in data.values():
                report["code_sha256"] = report["wrapper_sha256"]
        return module.LEAF, data

    with ThreadPoolExecutor(max_workers=3) as workers:
        reports = dict(workers.map(child, CHILDREN[step]))
    expected = {f"{os_name}-{isa}" for isa in SIZES[step] for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos"))}
    expected |= {key + "-sha" for key in expected if key != "linux-riscv64"}
    for name, report in reports.items():
        require(set(report) == expected, f"{name}: expected all 13 profiles")
    results, models = {}, {}
    with TemporaryDirectory(prefix="miller-step-linked-") as scratch:
        for isa in SIZES[step]:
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
                    wrapper = inspect(step, probe, platform, isa, children, nm, objdump)
                    key = isa + ("-adx" if isa == "x86_64" and fast_profile else "")
                    require(models.setdefault(key, wrapper) == wrapper, f"{target}: different Miller step image")
                    verify_object(step, obj, platform, isa, wrapper, nm, objdump)
                    code, sites, destinations, literals, parent, call = wrapper
                    receipt = {"archive_member_entry": index, "archive_sha256": BINDER.sha256(library),
                               "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                               "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                               "callee_deltas": destinations, "literal_sites": literals,
                               "parent_delta": parent, "parent_site": call,
                               "callee_code_sha256": {name: value["code_sha256"] for name, value in children.items()}}
                    if isa == "riscv64":
                        receipt["return_fetch_suffix"] = SUFFIX[step].hex()
                    if platform != "macos":
                        runner = folder / (("runner-sha" if fast_profile else "runner") + (".exe" if platform == "windows" else ""))
                        require(inspect(step, runner, platform, isa, children, nm, objdump) == wrapper, f"{target}: runner differs")
                        receipt["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                    results[target] = receipt
    require(set(results) == expected, "wrapper profile set differs")
    source = image_source(step, models)
    model = root / "lean/Models" / ("BlsMiller" + step.title() + "Image.lean")
    if generate is not None:
        generate.write_text(source)
    else:
        require(model.read_text() == source, f"Miller {step} model differs")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--step", choices=tuple(ORDER), required=True)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.step, args.build, "llvm-nm", ROOT, generate=args.generate), sort_keys=True))
