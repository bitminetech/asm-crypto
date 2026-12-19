#!/usr/bin/env python3
"""Bind the KZG verifier, its ten ordered calls, constants and incoming edge on all seven targets."""
import argparse
import re
import json
from pathlib import Path
import struct
import sys
import subprocess
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_bls_g1_add_linked_images import PAD
from check_bls_aggregate_linked_images import branch_target
from check_bls_sk_to_pk_linked_images import GENERATOR, public_entry
from check_bls_fp_mul_linked_images import EXPORTED
from check_p256_point_affine_linked_images import literal_address
from check_arm64_artifacts import require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_bls_fp_pow_linked_images import ONE, ONE_OFFSET, RV_ABSOLUTE_CALL, data_at, local_symbols
from check_bls_fp_sub_linked_images import chunks, relocs_at
from check_kzg_fr_inverse_linked_images import call_target, find_local

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_verify_impl"
SIZES = {"arm64": 716, "x86_64": 1690, "riscv64": 480}
PARENT = EXPORT = "crypto_kzg_verify_kzg_proof"
PARENT_SIZE = {"arm64": 292, "x86_64": 237, "riscv64": 258}
SUFFIX = bytes.fromhex("5971")
TWIST_GENERATOR = bytes.fromhex(
    "100a9402a28ff2f51a96b48726fbf5b380e52a3eb593a8a1e9ae3c1a9d999498"
    "6b36631863b7676fd7bc50439291810506f6239e75c0a9a5c360cdbc9dc5a0aa"
    "067886e2187eb13b67b34185ccb61a1b478515f20eedb6c2f3ed6073092a9211"
    "4a4c4960f80a734c5a9c365e1ffa7c595a630aaa6c85e6e75f490d6ee9b5efbb"
    "a225eff075a9d307e5da807e8efd83005db064df92fcc0addc61142b0a27aa18"
    "a0ebe43b6aacad863aa33dc94e5c4979edca3ca4505817e7f21bde63a1c22b0b"
)
LITERAL = {
    "x86_64": tuple((site, bytes.fromhex("488d05" if i % 2 == 0 else "488d0d"))
                    for i, site in enumerate((0x44, 0xfa, 0x15e, 0x2bf, 0x471, 0x5d2))),
    "arm64": ((0x44, 9), (0x80, 11), (0xc4, 9), (0x130, 11), (0x1d8, 9), (0x244, 11)),
    "riscv64": ((0x3e, 5), (0x60, 29), (0xa2, 5), (0xc4, 29), (0x13a, 5), (0x15c, 29)),
}
CHILDREN = {
    "crypto_kzg_fr_neg": "KzgFrNeg",
    "crypto_kzg_fr_canonical": "KzgFrCanonical",
    "crypto_bls_g1_mul": "BlsG1MulProfile",
    "crypto_bls_g1_add": "BlsG1AddStandard",
    "crypto_bls_fp2_neg": "BlsFp2NegStandard",
    "crypto_bls_g2_mul": "BlsG2MulProfile",
    "crypto_bls_g2_add": "BlsG2Add",
    "crypto_bls_pairing_check": "BlsPairingCheck",
}
TARGETS = tuple(CHILDREN)[:5] + tuple(CHILDREN)[:2] + tuple(CHILDREN)[5:]


def literal(isa, site):
    if (isa, site) in {("arm64", 0x164), ("x86_64", 0x32e)}:
        return 0, TWIST_GENERATOR[96:]
    if site == LITERAL[isa][0][0]:
        return 0, GENERATOR
    if site in (LITERAL[isa][2][0], LITERAL[isa][4][0]):
        return 0, TWIST_GENERATOR
    return (0 if isa == "x86_64" else ONE_OFFSET), ONE


def child_image(root, stem, isa, fast):
    text = (root / "lean/Models" / (stem + "Image.lean")).read_text()
    prefix = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86"}[isa]
    if isa == "x86_64" and fast and stem not in {"KzgFrNeg", "KzgFrCanonical", "BlsFp2NegStandard"}:
        prefix += "ADX"
    start = f"def {prefix}Instructions : List (Array UInt8) := ["
    require(text.count(start) == 1, f"{stem}: missing unique {prefix} instructions")
    rows = text.split(start)[1].split("\n]")[0]
    return bytes(int(byte, 16) for byte in re.findall(r"0x[0-9a-fA-F]{2}", rows))


def inspect(path, platform, isa, reports, nm, objdump):
    size = SIZES[isa]
    entry = find_local(path, LEAF, nm, size if platform == "linux" else None)
    raw = data_at(path, platform, isa, entry, size)
    code = chunks(path, entry, raw, isa, objdump)
    destinations = {}
    for child, image in reports.items():
        extent = len(image)
        symbol_size = extent
        address = (public_entry(path, platform, nm, extent + PAD[isa], child) if child == "crypto_bls_g1_add" else
                   find_local(path, child, nm, symbol_size if platform == "linux" else None))
        body = data_at(path, platform, isa, address, extent)
        require(body == image, f"{path}: wrong {child}")
        destinations[child] = address
    edges = calls(code, entry, isa)
    require([target for _, target in edges] == [destinations[name] for name in TARGETS],
            f"{path}: incorrect ordered KZG verification calls")
    literals = []
    extra = {"arm64": ((0x164, 0),), "x86_64": ((0x32e, bytes.fromhex("488d3d")),)}
    for site, reg in LITERAL[isa] + extra.get(isa, ()):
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
    if isa != "riscv64":
        require(literals[-1][1] == literals[2][1] + 96, f"{path}: incorrect Y address")
    require(literals[1][1] == literals[3][1] == literals[5][1] and literals[2][1] == literals[4][1],
            f"{path}: inconsistent literal addresses")
    if isa == "riscv64":
        require(data_at(path, platform, isa, entry + size, 2) == SUFFIX,
                f"{path}: wrong return fetch suffix")
    parent = public_entry(path, platform, nm, PARENT_SIZE[isa], PARENT)
    incoming = chunks(path, parent, data_at(path, platform, isa, parent, PARENT_SIZE[isa]), isa, objdump)
    sites = [site for site, target in calls(incoming, parent, isa) if target == entry]
    require(len(sites) == 1, f"{path}: expected one KZG verification call")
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
                     branches={},
                     targets_by_site=TARGETS)
        return
    patched = bytearray(linked)
    expected = []
    call_kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                 ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                 ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((platform, isa))
    for site, target in zip(sites, TARGETS, strict=True):
        if platform == "linux" and target == "crypto_bls_g1_add":
            if isa == "x86_64":
                expected.append((site + 1, "R_X86_64_PLT32", target + "-0x4"))
                patched[site:site + 5] = bytes.fromhex("e800000000")
            else:
                expected.append((site, "R_AARCH64_CALL26", target))
                patched[site:site + 4] = bytes.fromhex("00000094")
        elif call_kind:
            expected.append((site + (isa == "x86_64"), call_kind,
                             "_" + target if platform == "macos" and target == "crypto_bls_g1_add" else target))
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
    namespace = "Crypto.KzgVerifyImpl.Image"
    result = ["namespace " + namespace]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas, literals, parent, call = models[isa]
        result.extend(("", f"def {prefix}Calls : List Nat := {sites}",
                       f"def {prefix}ParentDelta : Int := {parent}", f"def {prefix}ParentCall : Nat := {call}"))
        for label, delta in zip(("Neg", "Canonical", "G1Mul", "G1Add", "Fp2Neg", "G2Mul", "G2Add", "Pairing"), deltas, strict=True):
            result.append(f"def {prefix}{label}Delta : Int := {delta}")
        result.append(f"def {prefix}GeneratorDelta : Int := {literals[0][1]}")
        result.append(f"def {prefix}TwistDelta : Int := {literals[2][1]}")
        offset = literals[1][1] + (0 if isa.startswith("x86") else ONE_OFFSET)
        result.append(f"def {prefix}OneDelta : Int := {offset}")
        if isa == "riscv64":
            result.append(f"def riscvReturnFetchSuffix : Array UInt8 := #{list(SUFFIX)}")
        result.append(f"def {prefix}Instructions : List (Array UInt8) := [")
        result.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]," for row in code)
        result.append("]")
    return "\n".join(result + ["", "end " + namespace, ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    require(Path(build).resolve() == (root / "build").resolve(), "must bind candidate build")

    expected = {f"{os_name}-{isa}" for isa in SIZES for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos"))}
    expected |= {key + "-sha" for key in expected if key != "linux-riscv64"}
    results, models = {}, {}
    with TemporaryDirectory(prefix="kzg-verify-impl-linked-") as scratch:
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
                    children = {name: child_image(root, stem, isa, fast_profile)
                                for name, stem in CHILDREN.items()}
                    wrapper = inspect(probe, platform, isa, children, nm, objdump)
                    key = isa + ("-adx" if isa == "x86_64" and fast_profile else "")
                    require(models.setdefault(key, wrapper) == wrapper, f"{target}: different KZG verification image")
                    verify_object(obj, platform, isa, wrapper, nm, objdump)
                    code, sites, destinations, literals, parent, call = wrapper
                    receipt = {"archive_member_entry": index, "archive_sha256": BINDER.sha256(library),
                               "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                               "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                               "callee_deltas": destinations, "literal_sites": literals,
                               "parent_delta": parent, "parent_site": call,
                               "callee_code_sha256": {name: BINDER.sha256(value) for name, value in children.items()}}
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
    model = root / "lean/Models" / "KzgVerifyImplImage.lean"
    if generate is not None:
        generate.write_text(source)
    else:
        require(model.read_text() == source, f"KZG verification model differs")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), sort_keys=True))
