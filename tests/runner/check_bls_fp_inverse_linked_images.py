#!/usr/bin/env python3
"""Bind the Fp inverse wrapper, fixed exponent, and exact Fp power closure."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
import check_bls_fp_pow_linked_images as power
from check_bls_fp_sqrt_linked_images import exponent_reference
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_sub_linked_images import chunks, signed
from check_kzg_fr_inverse_linked_images import find_local

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp_inverse"
IMAGE = Path("lean/Models/BlsFpInverseImage.lean")
EXPONENT = (power.mul.P - 2).to_bytes(48, "little")
SIZES = {"arm64": 0x50, "x86_64": 0x37, "riscv64": 0x52}
CALLERS = {
    "crypto_bls_g1_affine": {"arm64": 0x104, "x86_64": 0x11E, "riscv64": 0xBE},
    "crypto_bls_fp2_inverse": {"arm64": 0xB0, "x86_64": 0x96, "riscv64": 0x88},
    "crypto_bls_fp2_sqrt": {"arm64": 0x1FC, "x86_64": 0x2D7, "riscv64": 0x16E},
}


def power_calls(code, address, isa):
    if isa != "riscv64":
        return calls(code, address, isa)
    result = []
    offset = 0
    for index, instruction in enumerate(code):
        upper = int.from_bytes(instruction, "little")
        if len(instruction) == 4 and upper & 0xFFF == 0x097:  # auipc ra
            require(index + 1 < len(code), "missing Fp power call suffix")
            lower = int.from_bytes(code[index + 1], "little")
            require(len(code[index + 1]) == 4 and lower & 0xFFFFF == 0x080E7,
                    "expected jalr ra, ra for Fp power call")
            delta = (signed(upper >> 12, 20) << 12) + signed(lower >> 20, 12)
            result.append((offset, address + offset + delta))
        offset += len(instruction)
    return result


def caller_sites(path, os_name, isa, inverse, nm, objdump):
    result = {}
    for caller, sizes in CALLERS.items():
        address, raw = region(os_name, path, isa, caller, sizes[isa], nm)
        code = chunks(path, address, raw, isa, objdump)
        sites = [site for site, target in calls(code, address, isa) if target == inverse]
        require(len(sites) == 1, f"{path}: {caller} must have exactly one Fp inverse call")
        offset = 0
        for index, instruction in enumerate(code):
            if offset == sites[0]:
                require(index >= 2, f"{path}: incomplete Fp inverse argument setup in {caller}")
                result[caller] = (offset, b"".join(code[index - 2:index + 1]).hex())
                break
            offset += len(instruction)
        require(caller in result, f"{path}: Fp inverse call is not at an instruction boundary in {caller}")
    return result


def inspect(path, os_name, isa, child, nm, objdump):
    size = SIZES[isa]
    address = find_local(path, LEAF, nm, size if os_name == "linux" else None)
    code = chunks(path, address, power.data_at(path, os_name, isa, address, size), isa, objdump)
    destination, raw = region(os_name, path, isa, power.LEAF, len(child), nm)
    require(raw == child, f"{path}: linked Fp power bytes differ")
    branches = power_calls(code, address, isa)
    require(len(branches) == 1 and branches[0][1] == destination,
            f"{path}: Fp inverse must call its exact linked Fp power entry")
    site, exponent = exponent_reference(code, address, isa)
    require(power.data_at(path, os_name, isa, exponent, len(EXPONENT)) == EXPONENT,
            f"{path}: invalid Fp inverse exponent")
    return (code, branches[0][0], destination - address, site, exponent - address,
            caller_sites(path, os_name, isa, address, nm, objdump))


def image_source(models):
    lines = ["namespace Crypto.BlsFpInverse", "", "def exponentBytes : Array UInt8 := #["]
    rows = [EXPONENT[offset:offset + 12] for offset in range(0, len(EXPONENT), 12)]
    lines.append(",\n".join("  " + ", ".join(f"0x{byte:02x}" for byte in row) for row in rows))
    lines.extend(["]", ""])
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, call, delta, literal_site, literal_delta, callers = models[isa]
        lines.extend([
            f"def {name}CallSite : Nat := {call}",
            f"def {name}PowDelta : Int := {delta}",
            f"def {name}ExponentSite : Nat := {literal_site}",
            f"def {name}ExponentDelta : Nat := {literal_delta}",
            f"def {name}Instructions : List (Array UInt8) := [",
        ])
        lines.append(",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in row) + "]" for row in code))
        lines.extend(["]", ""])
        for caller, (site, setup) in callers.items():
            name_suffix = "".join(part.title() for part in caller.removeprefix("crypto_").split("_"))
            lines.append(f'def {name}{name_suffix}Call : Nat × String := ({site}, "{setup}")')
        lines.append("")
    return "\n".join(lines + ["end Crypto.BlsFpInverse", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link",
          ld64="ld64.lld", generate=None):
    children, models, products = power.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / power.IMAGE).read_text() == power.image_source(models), "FpPow model differs")
    require((root / power.mul.IMAGE).read_text() == power.mul.image_source(products), "FpMul model differs")
    bindings, report = {}, {}
    with TemporaryDirectory(prefix="bls-fp-inverse-linked-") as temp:
        for isa in SIZES:
            child = b"".join(models[isa][0])
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "windows", "macos"):
                target = f"{os_name}-{isa}"
                folder = build / target
                archive, obj = folder / "libasm-crypto.a", folder / power.mul.MEMBER
                archived, built = archive.read_bytes(), obj.read_bytes()
                require(BINDER.archive_object(archived, power.mul.MEMBER) == built,
                        f"{target}: built object differs from archive member")
                exported = ("_" if os_name == "macos" else "") + power.mul.EXPORTED
                index = BINDER.archive_binding(os_name, archived, built, exported.encode(), power.mul.MEMBER)
                probe = Path(temp) / target
                relink(isa, os_name, archive, probe, exported, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, child, nm, objdump)
                require(bindings.setdefault(isa, model) == model, f"{target}: inverse image differs within ISA")
                code, call, delta, site, exponent, callers = model
                record = {
                    "archive_member_entry": index, "archive_sha256": BINDER.sha256(archived),
                    "object_sha256": BINDER.sha256(built), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)), "call_site": call, "callee_delta": delta,
                    "exponent_site": site, "exponent_delta": exponent, "exponent_sha256": BINDER.sha256(EXPONENT),
                    "fp_pow": children[target], "caller_sites": callers,
                }
                if os_name != "macos":
                    runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(runner, os_name, isa, child, nm, objdump) == model,
                            f"{target}: linked inverse in runner differs from probe")
                    record["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                report[target] = record
    source = image_source(bindings)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / IMAGE).read_text() == source, "Lean inverse image differs from checked targets")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))
