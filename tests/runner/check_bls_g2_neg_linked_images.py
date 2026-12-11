#!/usr/bin/env python3
"""Bind the local G2 negation routine and its Fp2 and Fp dependencies."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_neg_standard_linked_images as fp2
from check_arm64_artifacts import require

G2 = "crypto_bls_g2_neg"
IMAGE = "lean/Models/BlsG2NegImage.lean"
# Function byte count, call instruction offset, and linked call width.
LAYOUT = {"arm64": (188, 156, 4), "x86_64": (405, 385, 5), "riscv64": (126, 92, 4)}


def call_target(code, entry, isa):
    _, site, width = LAYOUT[isa]
    instruction = code[site:site + width]
    if isa == "arm64":
        word = int.from_bytes(instruction, "little")
        require(word >> 26 == 0x25, "expected the direct G2 negation BL")
        return entry + site + 4 * fp2.add.signed(word & 0x3ffffff, 26)
    branches = fp2.calls([instruction], entry + site, isa)
    require(len(branches) == 1, "expected one direct G2 negation call")
    return branches[0][1]


def object_provenance(obj, os_name, isa, code, nm, objdump):
    size, site, width = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    entry, symbol_size = fp2.BINDER.symbol(obj, nm, leaf=G2, elf=os_name == "linux")
    original_size = size + 4 if isa == "riscv64" else size
    if os_name == "linux":
        require(symbol_size == original_size, f"{obj}: wrong local G2 function width")
    raw = bytes(fp2.BINDER.object_text(objdump, obj, section))[entry:entry + original_size]
    require(len(raw) == original_size, f"{obj}: incomplete local G2 entry")
    relocations = fp2.add.relocs_at(obj, entry, original_size, section, objdump)
    reloc = {
        ("windows", "arm64"): (site, "IMAGE_REL_ARM64_BRANCH26", fp2.LEAF),
        ("windows", "x86_64"): (site + 1, "IMAGE_REL_AMD64_REL32", fp2.LEAF),
        ("macos", "x86_64"): (site + 1, "X86_64_RELOC_BRANCH", fp2.LEAF),
    }.get((os_name, isa))
    if isa == "riscv64":
        require(relocations == [(site, "R_RISCV_CALL_PLT", fp2.LEAF), (site, "R_RISCV_RELAX", "*ABS*")],
                f"{obj}: unexpected relocations for local G2 call")
        expected_call = bytes.fromhex("97000000e7800000")
    elif reloc:
        require(relocations == [reloc], f"{obj}: unexpected relocations for local G2 call")
        expected_call = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
    else:
        require(not relocations, f"{obj}: unexpected relocations within local G2 routine")
        callee, _ = fp2.BINDER.symbol(obj, nm, leaf=fp2.LEAF)
        require(call_target(raw, entry, isa) == callee, f"{obj}: wrong local G2 callee")
        expected_call = code[site:site + width]
    require(raw == code[:site] + expected_call + code[site + width:],
            f"{obj}: local G2 entry differs outside the checked relocation")


def inspect(executable, os_name, isa, fp2_model, fp_model, nm, objdump):
    size, _, _ = LAYOUT[isa]
    entry, raw = fp2.region(os_name, executable, isa, G2, size, nm)
    callee, _ = fp2.BINDER.symbol(executable, nm, leaf=fp2.LEAF)
    require(call_target(raw, entry, isa) == callee, f"{executable}: wrong linked G2 callee")
    require(fp2.inspect(executable, os_name, isa, fp_model, nm, objdump) == fp2_model,
            f"{executable}: linked G2 callee differs from the checked Fp2 model")
    tail = fp2.add.elf_executable_bytes(executable, entry + size, 2).hex() if isa == "riscv64" else None
    return raw, fp2.add.chunks(executable, entry, raw, isa, objdump), callee - entry, tail


def verify(build, nm, objdump, lld, lld_link, ld64, accelerated=False):
    callee_receipts, callees, leaves = fp2.verify(build, nm, objdump, lld, lld_link, ld64, accelerated)
    receipts, models = {}, {}
    with TemporaryDirectory() as temporary:
        for isa in callees:
            platforms = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            for os_name in platforms:
                target = f"{os_name}-{isa}"
                folder = build / target
                archive = folder / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                obj = folder / ("bls12381x.o" if accelerated and isa == "x86_64" else fp2.add.MEMBER)
                receipt = callee_receipts[target]
                export = ("_" if os_name == "macos" else "") + fp2.add.EXPORTED
                probe = Path(temporary) / target
                fp2.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                raw, code, delta, tail = inspect(probe, os_name, isa, callees[isa], leaves[isa], nm, objdump)
                model = (code, delta)
                require(models.setdefault(isa, model) == model, f"{target}: linked G2 model differs within ISA")
                object_provenance(obj, os_name, isa, raw, nm, objdump)
                report = {
                    "callee_receipt": receipt,
                    "relink_sha256": fp2.BINDER.sha256(probe.read_bytes()),
                    "code_sha256": fp2.BINDER.sha256(raw),
                    "callee_delta": delta,
                }
                if tail is not None:
                    report["relink_return_fetch_suffix"] = tail
                if os_name != "macos":
                    runner = folder / (("runner-sha" if accelerated else "runner") + (".exe" if os_name == "windows" else ""))
                    actual_raw, actual_code, actual_delta, actual_tail = inspect(
                        runner, os_name, isa, callees[isa], leaves[isa], nm, objdump)
                    require((actual_raw, actual_code, actual_delta) == (raw, code, delta),
                            f"{target}: linked runner G2 body differs from relink")
                    if actual_tail is not None:
                        report["runner_return_fetch_suffix"] = actual_tail
                receipts[target] = report
    return receipts, models, callees, leaves


def image_source(models):
    source = ["namespace Crypto.BlsG2Neg"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, delta = models[isa]
        _, site, _ = LAYOUT[isa]
        source += ["", f"def {name}Fp2NegDelta : Int := {delta}", f"def {name}CallOffset : Nat := {site}",
                   f"def {name}Instructions : List (Array UInt8) := ["]
        rows = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "]" for instruction in code]
        source += [",\n".join(rows), "]"]
    return "\n".join(source + ["", "end Crypto.BlsG2Neg", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", accelerated=False):
    receipts, models, _, _ = verify(build, nm, objdump, lld, lld_link, ld64, accelerated)
    from generate_riscv64_sail_decode import instruction_chunks
    source = (root / IMAGE).read_text()
    for isa, (code, delta) in models.items():
        name = {"arm64": "arm64", "x86_64": "x86", "riscv64": "riscv"}[isa]
        require(tuple(code) == instruction_chunks("BlsG2Neg", f"{name}Instructions", has_namespace=False,
                                                   model_dir=(root / IMAGE).parent),
                f"{isa}: wrapper differs from the proved image")
        require(f"def {name}Fp2NegDelta : Int := {delta}\n" in source, f"{isa}: wrapper call delta differs")
    fp2.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64, accelerated=accelerated)
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    parser.add_argument("--accelerated", action="store_true")
    options = parser.parse_args()
    if options.derive_image:
        receipts, models, _, _ = verify(options.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        options.derive_image.write_text(image_source(models))
    else:
        receipts = check(options.build, "llvm-nm", ROOT, accelerated=options.accelerated)
    print(json.dumps(receipts, indent=2, sort_keys=True))
