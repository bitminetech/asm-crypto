#!/usr/bin/env python3
"""Bind the public KZG blob proof verifier, all six calls and five linked callees on seven targets."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_kzg_verify_impl_linked_images import child_image
import check_kzg_challenge_profiles as challenge
import check_kzg_bit_reversal_linked_images as bit_reversal
import check_kzg_roots_of_unity_linked_images as roots
from check_bls_sk_to_pk_linked_images import public_entry
from check_bls_fast_verify_linked_images import ROOT, BINDER, require, calls, chunks, relink, data_at
from check_bls_fp_sub_linked_images import relocs_at
from check_kzg_fr_inverse_linked_images import call_target, find_local

ENTRY = "crypto_kzg_verify_blob_kzg_proof"
SIZES = {"arm64": 344, "x86_64": 300, "riscv64": 320}
SITES = {"arm64": (88, 108, 144, 176, 188, 212), "x86_64": (73, 100, 136, 172, 188, 215),
         "riscv64": (68, 86, 124, 156, 166, 188)}
SUFFIX = bytes.fromhex("3571")
CHILDREN = {"crypto_kzg_validate_g1": "KzgValidateG1", "crypto_kzg_blob_to_poly": "KzgBlobToPoly",
            "crypto_kzg_evaluate": "KzgEvaluate", "crypto_kzg_verify_impl": "KzgVerifyImpl"}
TARGETS = ("crypto_kzg_validate_g1", "crypto_kzg_blob_to_poly", challenge.WRAPPER, "crypto_kzg_evaluate",
           "crypto_kzg_validate_g1", "crypto_kzg_verify_impl")
POOLS = {"arm64": ((104, 1),), "x86_64": ((93, 6),), "riscv64": ((78, 11),)}
VALUES = (4096,)


def pool_data(code, entry, isa, read):
    pools = []
    for (site, reg), value in zip(POOLS[isa], VALUES):
        pointer = bit_reversal.input_address(
            lambda address, size: code[address - entry:address - entry + size], isa, entry + site, reg)
        require(pointer % 8 == 0 and read(pointer, 8) == value.to_bytes(8, "little"),
                f"incorrect verify-blob-kzg-proof argument buffer at offset {site:#x}")
        pools.append(pointer)
    if isa == "arm64":
        literal = int.from_bytes(code[136:140], "little")
        require(literal & 0xff00001f == 0x58000009, "expected 64-bit capacity load into x9")
        delta = ((literal >> 5 & 0x7ffff) ^ 0x40000) - 0x40000
        pointer = entry + 136 + 4 * delta
        require(pointer % 8 == 0 and read(pointer, 8) == (131240).to_bytes(8, "little"),
                "incorrect challenge capacity")
        pools.append(pointer)
    return tuple(pools)


def provenance(obj, os_name, isa, code, pools, nm, objdump):
    size, sites = SIZES[isa], SITES[isa]
    section = "__text" if os_name == "macos" else ".text"
    original_size = size + (24 if isa == "riscv64" else 0)
    origin = public_entry(obj, os_name, nm, original_size, ENTRY)
    text = bytes(BINDER.object_text(objdump, obj, section))
    original = text[origin:origin + original_size]
    require(len(original) == original_size, f"{obj}: truncated verify-blob-kzg-proof instructions")
    relocations = relocs_at(obj, origin, original_size, section, objdump)
    reconstructed = bytearray(code)
    symbols = roots.local_addresses(obj, nm)
    if isa == "riscv64":
        raw_sites = [site + 4 * index for index, site in enumerate(sites)]
        expected = [(raw, kind, target) for raw, callee in zip(raw_sites, TARGETS)
                    for kind, target in (("R_RISCV_CALL_PLT", callee), ("R_RISCV_RELAX", "*ABS*"))]
        for (site, reg), value in zip(POOLS[isa], VALUES):
            raw = site + 4 * sum(call < site for call in sites)
            reloc = {(off, kind): target for off, kind, target in relocations}
            hi = reloc.get((raw, "R_RISCV_PCREL_HI20"))
            lo = reloc.get((raw + 4, "R_RISCV_PCREL_LO12_I"))
            require(hi in symbols and lo in symbols and symbols[lo] == origin + raw,
                    f"{obj}: misplaced verify-blob-kzg-proof input relocation")
            address = symbols[hi]
            require(text[address:address + 8] == value.to_bytes(8, "little"),
                    f"{obj}: wrong source verify-blob-kzg-proof argument bytes")
            expected.extend(((raw, "R_RISCV_PCREL_HI20", hi), (raw, "R_RISCV_RELAX", "*ABS*"),
                             (raw + 4, "R_RISCV_PCREL_LO12_I", lo), (raw + 4, "R_RISCV_RELAX", "*ABS*")))
            blank = ((reg << 7 | 0x17).to_bytes(4, "little")
                     + (reg << 15 | reg << 7 | 0x13).to_bytes(4, "little"))
            require(original[raw:raw + 8] == blank, f"{obj}: wrong verify-blob-kzg-proof input relocation placeholder")
            reconstructed[site:site + 8] = blank
        # Four failure branches span relaxed JALs. Check object and linked destinations.
        for raw, site, kind, target, initial, resolved in (
            (48, 48, "R_RISCV_BRANCH", 248, "63605300", "6368530a"),
            (76, 72, "R_RISCV_RVC_BRANCH", 280, "01e1", "45ed"),
            (98, 90, "R_RISCV_RVC_BRANCH", 218, "01e1", "25e5"),
            (190, 170, "R_RISCV_RVC_BRANCH", 312, "01e1", "3de9"),
        ):
            name = reloc.get((raw, kind))
            width = len(initial) // 2
            require(name in symbols and symbols[name] == origin + target and
                    original[raw:raw + width] == bytes.fromhex(initial) and
                    code[site:site + width] == bytes.fromhex(resolved),
                    f"{obj}: wrong failure branch at {site}")
            expected.append((raw, kind, name))
            reconstructed[site:site + width] = original[raw:raw + width]
        placeholder = bytes.fromhex("97000000e7800000")
        for raw, linked_site in reversed(list(zip(raw_sites, sites))):
            require(original[raw:raw + 8] == placeholder, f"{obj}: wrong verify-blob-kzg-proof JAL relaxation placeholder")
            reconstructed[linked_site:linked_site + 4] = placeholder
    else:
        expected = []
        kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
        for site, callee in zip(sites, TARGETS):
            target = callee
            relocation = kind
            if relocation:
                expected.append((site + int(isa == "x86_64"), relocation, target))
                placeholder = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
                require(original[site:site + len(placeholder)] == placeholder,
                        f"{obj}: wrong verify-blob-kzg-proof call relocation placeholder")
                reconstructed[site:site + len(placeholder)] = placeholder
            else:
                require(call_target(original, origin, site, isa) == symbols[target],
                        f"{obj}: resolved verify-blob-kzg-proof call reaches wrong local symbol")
        if (os_name, isa) == ("macos", "x86_64"):
            anchors = ("_crypto_kzg_recover_cells_and_kzg_proofs",)
            for (site, _), delta, anchor, value in zip(POOLS[isa], pools, anchors, VALUES):
                pos = site + 3
                expected.append((pos, "X86_64_RELOC_SIGNED", anchor))
                addend = int.from_bytes(original[pos:pos + 4], "little", signed=True)
                address = symbols[anchor] + addend
                require(address == origin + delta and text[address:address + 8] == value.to_bytes(8, "little"),
                        f"{obj}: wrong Mach-O verify-blob-kzg-proof input relocation addend")
                reconstructed[pos:pos + 4] = original[pos:pos + 4]
        else:
            require(pool_data(original, origin, isa, lambda address, length: text[address:address + length]) ==
                    tuple(origin + delta for delta in pools), f"{obj}: verify-blob-kzg-proof pool addresses differ")
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected verify-blob-kzg-proof relocation")
    require(reconstructed == original, f"{obj}: verify-blob-kzg-proof image differs outside checked relocations")


def images(root, isa, fast):
    return {name: child_image(root, stem, isa, fast and stem != "KzgBlobToPoly")
            for name, stem in CHILDREN.items()}


def inspect(path, platform, isa, reports, nm, objdump, sha):
    size = SIZES[isa]
    entry = public_entry(path, platform, nm, size, ENTRY)
    code = chunks(path, entry, data_at(path, platform, isa, entry, size), isa, objdump)
    reports = {**reports, challenge.WRAPPER: bytes.fromhex(sha["code"])}
    destinations = {}
    for child, image in reports.items():
        extent = len(image)
        callee = find_local(path, child, nm, extent if platform == "linux" else None)
        require(data_at(path, platform, isa, callee, extent) == image, f"{path}: wrong {child}")
        destinations[child] = callee
    edges = calls(code, entry, isa)
    require(destinations[challenge.WRAPPER] == sha["entry"], f"{path}: challenge placement differs")
    require(tuple(site for site, _ in edges) == SITES[isa], f"{path}: call sites differ")
    pools = pool_data(b"".join(code), entry, isa, lambda addr, length: data_at(path, platform, isa, addr, length))
    require([dest for _, dest in edges] == [destinations[name] for name in TARGETS],
            f"{path}: incorrect KZG verification calls")
    if isa == "riscv64":
        require(data_at(path, platform, isa, entry + size, 2) == SUFFIX,
                f"{path}: wrong return fetch suffix")
    return code, [site for site, _ in edges], [dest - entry for _, dest in edges], tuple(p - entry for p in pools)


def image_source(models):
    namespace = "Crypto.KzgVerifyBlobKzgProof.Image"
    result = ["namespace " + namespace]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas, pools = models[isa]
        result.append("")
        for name, site in zip(("Commitment", "Parse", "Challenge", "Evaluate", "Proof", "Verify"), sites, strict=True):
            result.append(f"def {prefix}{name}Call : Nat := {site}")
        result.append(f"def {prefix}G1Delta : Int := {deltas[0]}")
        result.append(f"def {prefix}ParseDelta : Int := {deltas[1]}")
        result.append(f"def {prefix}ChallengeDelta : Int := {deltas[2]}")
        result.append(f"def {prefix}EvaluateDelta : Int := {deltas[3]}")
        result.append(f"def {prefix}VerifyDelta : Int := {deltas[5]}")
        result.append(f"def {prefix}CountDelta : Int := {pools[0]}")
        if isa == "arm64":
            result.append(f"def arm64CapacityDelta : Int := {pools[1]}")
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
    hashed = challenge.check(build, root)
    require(set(hashed) == expected, "challenge profiles differ")
    results, models = {}, {}
    with TemporaryDirectory(prefix="kzg-verify-blob-kzg-proof-linked-") as scratch:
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
                    export = ("_" if platform == "macos" else "") + ENTRY
                    require(subprocess.check_output(["llvm-ar", "p", str(archive), member_name]) == member, f"{target}: wrong archive member")
                    index = BINDER.archive_binding(platform, library, member, export.encode(), member_name)
                    probe = Path(scratch) / target
                    relink(isa, platform, archive, probe, export, lld, lld_link, ld64)
                    children = images(root, isa, fast_profile)
                    wrapper = inspect(probe, platform, isa, children, nm, objdump, hashed[target]["probe"])
                    key = isa + ("-adx" if isa == "x86_64" and fast_profile else "")
                    require(models.setdefault(key, wrapper) == wrapper, f"{target}: different KZG verification image")
                    code, sites, destinations, pools = wrapper
                    provenance(obj, platform, isa, b"".join(code), pools, nm, objdump)
                    receipt = {"archive_member_entry": index, "archive_sha256": BINDER.sha256(library),
                               "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                               "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                               "callee_deltas": destinations, "pool_deltas": pools,
                               "callee_hash": hashed[target],
                               "callee_code_sha256": {name: BINDER.sha256(value) for name, value in children.items()}}
                    if isa == "riscv64":
                        receipt["return_fetch_suffix"] = SUFFIX.hex()
                    if platform != "macos":
                        runner = folder / (("runner-sha" if fast_profile else "runner") + (".exe" if platform == "windows" else ""))
                        require(inspect(runner, platform, isa, children, nm, objdump, hashed[target]["runner"]) == wrapper, f"{target}: runner differs")
                        receipt["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                    results[target] = receipt
            return results, models

        with ThreadPoolExecutor(max_workers=3) as workers:
            for entries, copies in workers.map(bind, SIZES):
                results.update(entries)
                models.update(copies)
    require(set(results) == expected, "wrapper profile set differs")
    source = image_source(models)
    model = root / "lean/Models" / "KzgVerifyBlobKzgProofImage.lean"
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
