#!/usr/bin/env python3
"""Bind the public KZG proof verifier, all five calls and three linked callees on seven targets."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_kzg_verify_impl_linked_images import child_image
from check_bls_core_verify_linked_images import verify_riscv
from check_bls_sk_to_pk_linked_images import public_entry
from check_bls_fast_verify_linked_images import ROOT, BINDER, require, calls, chunks, relink, local_symbols, data_at
from check_bls_fp_sub_linked_images import relocs_at
from check_kzg_fr_inverse_linked_images import call_target, find_local

ENTRY = "crypto_kzg_verify_kzg_proof"
SIZES = {"arm64": 292, "x86_64": 237, "riscv64": 258}
SUFFIX = bytes.fromhex("0100")
CHILDREN = {"crypto_kzg_validate_g1": "KzgValidateG1", "crypto_kzg_fr_from_bytes": "KzgFrFromBytes",
            "crypto_kzg_verify_impl": "KzgVerifyImpl"}
TARGETS = ("crypto_kzg_validate_g1", "crypto_kzg_fr_from_bytes", "crypto_kzg_fr_from_bytes",
           "crypto_kzg_validate_g1", "crypto_kzg_verify_impl")
BRANCHES = {56: "R_RISCV_BRANCH", 76: "R_RISCV_RVC_BRANCH", 92: "R_RISCV_RVC_BRANCH",
            108: "R_RISCV_RVC_BRANCH", 124: "R_RISCV_RVC_BRANCH"}


def images(root, isa, fast):
    return {name: child_image(root, stem, isa, fast and stem != "KzgFrFromBytes")
            for name, stem in CHILDREN.items()}


def inspect(path, platform, isa, reports, nm, objdump):
    size = SIZES[isa]
    entry = public_entry(path, platform, nm, size, ENTRY)
    code = chunks(path, entry, data_at(path, platform, isa, entry, size), isa, objdump)
    destinations = {}
    for child, image in reports.items():
        extent = len(image)
        callee = find_local(path, child, nm, extent if platform == "linux" else None)
        require(data_at(path, platform, isa, callee, extent) == image, f"{path}: wrong {child}")
        destinations[child] = callee
    edges = calls(code, entry, isa)
    require([dest for _, dest in edges] == [destinations[name] for name in TARGETS],
            f"{path}: incorrect KZG verification calls")
    if isa == "riscv64":
        require(data_at(path, platform, isa, entry + size, 2) == SUFFIX,
                f"{path}: wrong return fetch suffix")
    return code, [site for site, _ in edges], [dest - entry for _, dest in edges]


def verify_object(obj, platform, isa, model, nm, objdump):
    code, sites, _ = model
    size = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    start = public_entry(obj, platform, nm, size, ENTRY)
    section = "__text" if platform == "macos" else ".text"
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[start:start + size]
    linked = b"".join(code)
    relocs = relocs_at(obj, start, size, section, objdump)
    symbols = local_symbols(obj, nm)
    if isa == "riscv64":
        verify_riscv(obj, raw, linked, start, sites, [], relocs, symbols, text,
                     branches=BRANCHES, targets_by_site=TARGETS)
        return
    patched = bytearray(linked)
    expected = []
    kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
            ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
            ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((platform, isa))
    for site, name in zip(sites, TARGETS, strict=True):
        if kind:
            expected.append((site + (isa == "x86_64"), kind, name))
            placeholder = bytes.fromhex("e800000000" if isa == "x86_64" else "00000094")
            patched[site:site + len(placeholder)] = placeholder
        else:
            require(call_target(raw, start, site, isa) == symbols[name], f"{obj}: incorrect resolved call")
    require(sorted(relocs) == expected, f"{obj}: unexpected verification relocation")
    require(patched == raw, f"{obj}: bytes differ outside the verification relocation")


def image_source(models):
    namespace = "Crypto.KzgVerifyKzgProof.Image"
    result = ["namespace " + namespace]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas = models[isa]
        result.append("")
        for name, site in zip(("Commitment", "Z", "Y", "Proof", "Verify"), sites, strict=True):
            result.append(f"def {prefix}{name}Call : Nat := {site}")
        result.append(f"def {prefix}G1Delta : Int := {deltas[0]}")
        result.append(f"def {prefix}ScalarDelta : Int := {deltas[1]}")
        result.append(f"def {prefix}VerifyDelta : Int := {deltas[4]}")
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
    with TemporaryDirectory(prefix="kzg-verify-kzg-proof-linked-") as scratch:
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
                    wrapper = inspect(probe, platform, isa, children, nm, objdump)
                    key = isa + ("-adx" if isa == "x86_64" and fast_profile else "")
                    require(models.setdefault(key, wrapper) == wrapper, f"{target}: different KZG verification image")
                    verify_object(obj, platform, isa, wrapper, nm, objdump)
                    code, sites, destinations = wrapper
                    receipt = {"archive_member_entry": index, "archive_sha256": BINDER.sha256(library),
                               "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                               "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                               "callee_deltas": destinations,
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
            for entries, copies in workers.map(bind, SIZES):
                results.update(entries)
                models.update(copies)
    require(set(results) == expected, "wrapper profile set differs")
    source = image_source(models)
    model = root / "lean/Models" / "KzgVerifyKzgProofImage.lean"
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
