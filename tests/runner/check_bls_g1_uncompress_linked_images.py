#!/usr/bin/env python3
"""Bind G1 uncompression, its Montgomery constants and callees on all seven targets."""
import argparse
import json
from pathlib import Path
import struct
import sys
import subprocess
from types import SimpleNamespace
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_fp_add_standard_linked_images as add
import check_bls_fp_from_bytes_standard_images as decode
import check_bls_fp_mul_linked_images as mul_binder
import check_bls_fp_neg_standard_linked_images as neg
import check_bls_fp_sign_bit_standard_images as sign
import check_bls_fp_sqrt_standard_linked_images as sqrt
from check_arm64_artifacts import require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_pow_linked_images import ONE, ONE_OFFSET, RV_ABSOLUTE_CALL, data_at, local_symbols
from check_bls_fp_sub_linked_images import chunks, relocs_at, signed
from check_kzg_fr_inverse_linked_images import call_target, find_local, rv_local_target

ROOT = Path(__file__).resolve().parents[2]
IMAGE = Path("lean/Models/BlsG1UncompressImage.lean")
ENTRY = "crypto_bls_g1_uncompress"
EXPORT = "crypto_bls_g1_decode"
SIZES = {"arm64": 0x258, "x86_64": 0x401, "riscv64": 0x1EA}
mul = SimpleNamespace(LEAF="crypto_bls_fp_mul_standard", P=mul_binder.P,
                      EXPORTED=mul_binder.EXPORTED, MEMBER=mul_binder.MEMBER,
                      LAYOUT={"arm64": (183, 1824), "x86_64": (62, 2207), "riscv64": (243, 2474)})
CHILDREN = (decode, mul, add, sqrt, sign, neg)
CALL_ORDER = (decode.LEAF, mul.LEAF, mul.LEAF, add.LEAF, sqrt.LEAF, sign.LEAF, neg.LEAF)
FOUR = (4 * 2**384 % mul.P).to_bytes(48, "little")
RV_BRANCHES = {
    0x28: "R_RISCV_BRANCH", 0x30: "R_RISCV_BRANCH", 0x38: "R_RISCV_BRANCH",
    0x78: "R_RISCV_BRANCH", 0xD4: "R_RISCV_RVC_JUMP", 0x108: "R_RISCV_RVC_BRANCH",
    0x146: "R_RISCV_RVC_BRANCH", 0x15E: "R_RISCV_BRANCH",
}


def literal_references(code, entry, isa):
    references = []
    pc = entry
    for index, instruction in enumerate(code):
        word = int.from_bytes(instruction, "little")
        prefix = instruction[:3]
        if isa == "x86_64" and prefix in (b"\x48\x8d\x0d", b"\x48\x8d\x35"):
            displacement, = struct.unpack_from("<i", instruction, 3)
            references.append((pc - entry, pc + len(instruction) + displacement, prefix[-1] == 0x0D))
        elif isa == "arm64" and word & 0x9F00001F in (0x1000000B, 0x10000009):
            one = word & 0x1F == 11
            require(not one or code[index + 1] == bytes.fromhex("6be10091"), "incorrect ARM64 Montgomery-one offset")
            delta = signed(((word >> 5 & 0x7FFFF) << 2) | (word >> 29 & 3), 21)
            references.append((pc - entry, pc + delta, one))
        elif isa == "riscv64" and len(instruction) == 4 and word & 0xFFF in (0xE97, 0x597):
            one = word & 0xFFF == 0xE97
            addi = int.from_bytes(code[index + 1], "little")
            require(addi & 0xFFFFF == (0xE8E93 if one else 0x58593), "incorrect RISC-V literal ADDI")
            require(not one or code[index + 2] == bytes.fromhex("938e8e03"), "incorrect RISC-V Montgomery-one offset")
            delta = signed(word >> 12, 20) * 4096 + signed(addi >> 20, 12)
            references.append((pc - entry, pc + delta, one))
        pc += len(instruction)
    require([one for _, _, one in references] == [True, True, False, True], "unexpected G1 literal references")
    require(references[0][1] == references[1][1] == references[3][1], "different Montgomery-one addresses")
    return references


def inspect(path, platform, isa, reports, nm, objdump, accelerated=False):
    size = SIZES[isa]
    entry = find_local(path, ENTRY, nm, size if platform == "linux" else None)
    code = chunks(path, entry, data_at(path, platform, isa, entry, size), isa, objdump)
    destinations = {}
    for child in CHILDREN:
        size = child.SIZES[isa] if hasattr(child, "SIZES") else child.LAYOUT[isa][1]
        if child is mul and accelerated and isa == "x86_64":
            size = 2099
        if child is sqrt:
            address = find_local(path, child.LEAF, nm, size if platform == "linux" else None)
            raw = data_at(path, platform, isa, address, size)
        else:
            address, raw = region(platform, path, isa, child.LEAF, size, nm)
        require(BINDER.sha256(raw) == reports[child.LEAF]["code_sha256"], f"{path}: wrong {child.LEAF} implementation")
        destinations[child.LEAF] = address
    edges = calls(code, entry, isa)
    require([target for _, target in edges] == [destinations[name] for name in CALL_ORDER], f"{path}: incorrect G1 calls")
    literals = literal_references(code, entry, isa)
    for _, address, one in literals:
        offset = ONE_OFFSET if one and isa != "x86_64" else 0
        require(data_at(path, platform, isa, address + offset, 48) == (ONE if one else FOUR),
                f"{path}: incorrect Montgomery constant")
    if isa == "riscv64":
        data_at(path, platform, isa, entry + SIZES[isa], 2)
    return code, [site for site, _ in edges], [address - entry for address in destinations.values()], [
        (site, address - entry, one) for site, address, one in literals
    ]


def branch_target(code, site, kind):
    if kind != "R_RISCV_RVC_BRANCH":
        return rv_local_target(code, site, kind)
    word, = struct.unpack_from("<H", code, site)
    require(word & 0xC003 == 0xC001, "expected RISC-V compressed conditional branch")
    delta = ((word >> 12 & 1) << 8) | ((word >> 10 & 3) << 3) | ((word >> 5 & 3) << 6)
    delta |= ((word >> 3 & 3) << 1) | ((word >> 2 & 1) << 5)
    return site + signed(delta, 9), 2, 0x1C7C


def verify_riscv(obj, raw, linked, start, sites, literals, relocs, symbols, text):
    source_sites = [site + 4 * index for index, site in enumerate(sites)]
    def relaxed(site):
        return site - 4 * sum(call < site for call in source_sites)

    expected = list(RV_BRANCHES.items())
    patched = bytearray(linked)
    targets = {(offset, kind): name for offset, kind, name in relocs}
    for site, _, one in literals:
        source = site + 4 * sum(call < site for call in sites)
        expected.extend(((source, "R_RISCV_PCREL_HI20"), (source, "R_RISCV_RELAX"),
                         (source + 4, "R_RISCV_PCREL_LO12_I"), (source + 4, "R_RISCV_RELAX")))
        address = symbols[targets[(source, "R_RISCV_PCREL_HI20")]] + (ONE_OFFSET if one else 0)
        require(symbols[targets[(source + 4, "R_RISCV_PCREL_LO12_I")]] == start + source and
                text[address:address + 48] == (ONE if one else FOUR), f"{obj}: incorrect constant relocation")
        patched[site:site + 8] = bytes.fromhex("970e0000938e0e00" if one else "9705000093850500")
    for offset, kind in RV_BRANCHES.items():
        site = relaxed(offset)
        target, width, mask = branch_target(linked, site, kind)
        require(target == relaxed(symbols[targets[(offset, kind)]] - start), f"{obj}: incorrect local branch")
        word = int.from_bytes(linked[site:site + width], "little")
        patched[site:site + width] = (word & ~mask).to_bytes(width, "little")
    for source, site, target in reversed(list(zip(source_sites, sites, CALL_ORDER, strict=True))):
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
        require(text[literal:literal + 48] == (ONE if one else FOUR), f"{obj}: wrong literal bytes")
        if platform == "macos" and isa == "x86_64":
            name = "_" + mul.EXPORTED
            expected.append((site + 3, "X86_64_RELOC_SIGNED", name))
            struct.pack_into("<i", patched, site + 3, address - symbols[name])
    require(sorted(relocs) == sorted(expected), f"{obj}: unexpected relocations")
    require(patched == raw, f"{obj}: bytes differ outside checked relocations")


def image_source(models):
    result = ["namespace Crypto.BlsG1Uncompress"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, destinations, literals = models[isa]
        result.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for name, delta in zip(("FromBytes", "Mul", "Add", "Sqrt", "SignBit", "Neg"), destinations, strict=True):
            result.append(f"def {prefix}{name}Delta : Int := {delta}")
        result.extend((f"def {prefix}OneDelta : Nat := {literals[0][1] + (0 if isa == 'x86_64' else ONE_OFFSET)}",
                       f"def {prefix}FourDelta : Nat := {literals[2][1]}",
                       f"def {prefix}Instructions : List (Array UInt8) := ["))
        result.append(",\n".join("  #[" + ", ".join(f"0x{b:02x}" for b in row) + "]" for row in code))
        result.append("]")
    return "\n".join(result + ["", "end Crypto.BlsG1Uncompress", ""])


def check_arm_literal_model(root):
    # These exact little-endian words are the data consumed by the Lean
    # ImageLiterals adapter; the linked-image and child binders check the
    # corresponding byte strings at each decoded literal address.
    source = (root / "lean/Proofs/BlsG1Uncompress/ARMImageLiterals.lean").read_text()
    p = mul.P
    expected = {
        "one": 2**384 % p,
        "four": 4 * 2**384 % p,
        "parserRadix": 2**768 % p,
        "rootExponent": (p + 1) // 4,
        "rootOne": 2**384 % p,
        "_": p,
    }
    for kind, value in expected.items():
        lhs = "_" if kind == "_" else "." + kind
        words = ", ".join(f"0x{(value >> (64 * i)) & (2**64 - 1):016x}" for i in range(6))
        require(f"  | {lhs} => ⟨{words}⟩" in source,
                f"ARM Lean literal words differ for {kind}")
    require("= 0x89f3fffcfffcfffd#64" in source, "ARM Lean Montgomery inverse differs")


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    require(Path(build).resolve() == (root / "build").resolve(), "must bind candidate build")
    check_arm_literal_model(root)
    tools = (nm, objdump, lld, lld_link, ld64)
    # Run child binders in isolated processes: several older checkers mutate the
    # common multiplication binder at import time.
    def child(script, accelerated=False):
        command = [sys.executable, "-I", str(root / "tests/runner" / script), "--build", str(build)]
        if accelerated:
            command.append("--accelerated")
        return json.loads(subprocess.check_output(command, text=True))
    def variants(script):
        base = child(script)
        fast = child(script, True)
        return base | {key + "-sha": value for key, value in fast.items()}
    reports = {
        decode.LEAF: variants("check_bls_fp_from_bytes_standard_images.py"),
        add.LEAF: variants("check_bls_fp_add_standard_linked_images.py"),
        neg.LEAF: variants("check_bls_fp_neg_standard_linked_images.py"),
        sign.LEAF: child("check_bls_fp_sign_bit_standard_images.py"),
        sqrt.LEAF: child("check_bls_fp_sqrt_standard_linked_images.py"),
    }
    import check_bls_fp_mul_standard_images as staged
    saved_leaf, saved_layout = mul_binder.LEAF, mul_binder.LAYOUT
    try:
        require(staged.IMAGE.read_text() == staged.extract(build), "staged multiplication image differs")
        mul_binder.LEAF = mul.LEAF
        mul_binder.LAYOUT = mul.LAYOUT
        baseline, _ = mul_binder.verify(build, *tools)
        mul_binder.LAYOUT = {"x86_64": (62, 2099)}
        fast, _ = mul_binder.verify(build, *tools, accelerated=True)
    finally:
        mul_binder.LEAF, mul_binder.LAYOUT = saved_leaf, saved_layout
    # ARM64 accelerated archive contains the same field object as baseline;
    # the parser check binds it to that selected accelerated archive.
    mul_fast = {key + "-sha": value for key, value in fast.items()}
    for os_name in ("linux", "windows", "macos"):
        key = f"{os_name}-arm64"
        mul_fast[key + "-sha"] = dict(baseline[key], code_sha256=reports[decode.LEAF][key + "-sha"]["fp_mul_code_sha256"])
        require(mul_fast[key + "-sha"]["code_sha256"] == baseline[key]["code_sha256"], "accelerated ARM product differs")
    reports[mul.LEAF] = baseline | mul_fast
    expected = {f"{os_name}-{isa}" for isa in SIZES for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos"))}
    expected |= {key + "-sha" for key in expected if key != "linux-riscv64"}
    for name, report in reports.items():
        require(set(report) == expected, f"{name}: expected all 13 profiles")
    results, models = {}, {}
    with TemporaryDirectory(prefix="bls-g1-uncompress-linked-") as scratch:
        for isa in SIZES:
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
                    wrapper = inspect(probe, platform, isa, children, nm, objdump, fast_profile)
                    key = isa + ("-adx" if isa == "x86_64" and fast_profile else "")
                    require(models.setdefault(key, wrapper) == wrapper, f"{target}: different G1 uncompression image")
                    verify_object(obj, platform, isa, wrapper, nm, objdump)
                    code, sites, destinations, literals = wrapper
                    receipt = {"archive_member_entry": index, "archive_sha256": BINDER.sha256(library),
                               "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                               "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                               "callee_deltas": destinations, "literal_sites": literals,
                               "callee_code_sha256": {name: value["code_sha256"] for name, value in children.items()}}
                    if platform != "macos":
                        runner = folder / (("runner-sha" if fast_profile else "runner") + (".exe" if platform == "windows" else ""))
                        require(inspect(runner, platform, isa, children, nm, objdump, fast_profile) == wrapper, f"{target}: runner differs")
                        receipt["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                    results[target] = receipt
    require(set(results) == expected, "wrapper profile set differs")
    source = image_source(models)
    adx = image_source({"arm64": models["arm64"], "riscv64": models["riscv64"], "x86_64": models["x86_64-adx"]})
    adx = adx.replace("namespace Crypto.BlsG1Uncompress", "namespace Crypto.BlsG1Uncompress.ADX", 1).replace("end Crypto.BlsG1Uncompress", "end Crypto.BlsG1Uncompress.ADX")
    adx_path = root / "lean/Models/BlsG1UncompressADXImage.lean"
    if generate is None:
        require((root / IMAGE).read_text() == source and adx_path.read_text() == adx, "G1 uncompression images differ")
    else:
        generate.write_text(source)
        adx_path.write_text(adx)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
