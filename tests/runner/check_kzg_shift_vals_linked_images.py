#!/usr/bin/env python3
"""Bind the local KZG shift loop, its Montgomery one, and both linked FrMul sites."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_fr_from_u64_linked_images as u64
import check_kzg_fr_inverse_linked_images as pow_images
import check_kzg_fr_mul_linked_images as mul
from check_arm64_artifacts import require
from check_kzg_roots_of_unity_linked_images import local_addresses
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgShiftValsImage.lean"
ENTRY = "crypto_kzg_shift_vals"
LAYOUT = {
    "arm64": ("arm64", 0xc0, (0x5c, 0x80), 0x2c),
    "x86_64": ("x86", 0xbf, (0x5b, 0x8c), 0x17),
    "riscv64": ("riscv", 0xbe, (0x52, 0x7c), 0x24),
}


COSET = "crypto_kzg_coset_fft"
INTERPOLATE = "crypto_kzg_interpolate"

# The coset wrapper saves the incoming count pointer in a nonvolatile
# register. The forward shift takes the original pointer and the inverse
# shift restores it after the FFT. Both factors are PC-relative literals.
COSET_PREFIX = {
    "arm64": bytes.fromhex("fd7bbaa9fd030091f35301a9f55b02a9f76303a9f96b04a9fb7305a9f30300aaf40301aaf50302aaf60303aa690040f9290100b5"),
    "x86_64": bytes.fromhex("535541544155415641574883ec084889fb4889f54989d44989cd488b014885c0751f"),
    "riscv64": bytes.fromhex("597106e022e426e84aec4ef052f456f85afcdee0e2e4e6e8eaeceef0aa842e89b289368a83b20600639f0200"),
}
SITES = {
    "arm64": (56, "a2020010", 100, "e00313aae10314aa42020010", 1152),
    "x86_64": (41, "488d153f000000", 83, "4889df4889ee488d1535000000", 137),
    "riscv64": (52, "1706000013064605", 86, "2685ca851706000013062605", 142),
}


def caller_bindings(path, os_name, isa, nm, entry):
    read = lambda address, size: pow_images.code_at(path, os_name, isa, address, size, ENTRY)
    coset = pow_images.find_local(path, COSET, nm)
    interpolate = pow_images.find_local(path, INTERPOLATE, nm)
    prefix = COSET_PREFIX[isa]
    require(read(coset, len(prefix)) == prefix, f"{path}: coset count pointer save differs")
    forward, got_forward, inverse, got_inverse, fixed = SITES[isa]
    width = 5 if isa == "x86_64" else 4
    results = {}
    for branch, site, setup in (("forward", forward, got_forward), ("inverse", inverse, got_inverse)):
        expected = bytes.fromhex(setup)
        origin = coset + site - len(expected)
        code = read(origin, len(expected) + width)
        require(code[:-width] == expected, f"{path}: coset {branch} call registers differ")
        require(pow_images.call_target(code, origin, len(expected), isa) == entry,
                f"{path}: coset {branch} calls a different target")
        results[f"coset_{branch}"] = {"offset": site, "setup_sha256": pow_images.digest(expected)}
    pc = interpolate + fixed
    if isa == "arm64":
        window = read(pc - 12, 12)
        require(window[:4] == bytes.fromhex("e00313aa") and window[8:] == bytes.fromhex("c2022091"),
                f"{path}: interpolation state/factor registers differ")
        adr, = struct.unpack_from("<I", window, 4)
        require(adr & 0x9F00001F == 0x10000001, f"{path}: expected ADR x1, count")
        count = pc - 8 + pow_images.fr.signed(((adr >> 5 & 0x7FFFF) << 2) | (adr >> 29 & 3), 21)
    elif isa == "x86_64":
        window = read(pc - 17, 17)
        require(window[:6] == bytes.fromhex("4889df 488d35") and window[10:] == bytes.fromhex("498d9500080000"),
                f"{path}: interpolation state/count/factor registers differ")
        count = pc - 7 + int.from_bytes(window[6:10], "little", signed=True)
    else:
        window = read(pc - 12, 12)
        require(window == bytes.fromhex("2685 d685 8542 ae02 33065a00"),
                f"{path}: interpolation state/count/factor registers differ")
        initializer = interpolate + 0x54
        upper, lower, move = struct.unpack("<IIH", read(initializer, 10))
        require(upper & 0xFFF == 0xA97 and lower & 0xFFFFF == 0xA8A93 and move == 0x8556,
                f"{path}: interpolation count initialization differs")
        count = initializer + pow_images.fr.signed(upper >> 12, 20) * 4096 + pow_images.fr.signed(lower >> 20, 12)
    require(count % 8 == 0 and read(count, 8) == (64).to_bytes(8, "little"),
            f"{path}: interpolation count is not an aligned LE64 64")
    require(pow_images.call_target(read(pc, width), pc, 0, isa) == entry,
            f"{path}: interpolation calls a different target")
    results["interpolate"] = {"offset": fixed, "count_address": count, "setup_sha256": pow_images.digest(window)}
    return results


def one_pointer(code, base, site, isa):
    if isa == "x86_64":
        return pow_images.literal_pointer(code, base, site, isa, inverse=False)
    word, = struct.unpack_from("<I", code, site)
    if isa == "arm64":
        require(word & 0x9F00001F == 0x1000000B, "expected ADR x11 for Montgomery one")
        displacement = ((word >> 5 & 0x7FFFF) << 2) | (word >> 29 & 3)
        return base + site + pow_images.fr.signed(displacement, 21)
    lower, = struct.unpack_from("<I", code, site + 4)
    require(word & 0xFFF == 0xE97 and lower & 0xFFFFF == 0xE8E93,
            "expected AUIPC t4; ADDI t4, t4 for Montgomery one")
    return base + site + pow_images.fr.signed(word >> 12, 20) * 4096 + pow_images.fr.signed(lower >> 20, 12)


def riscv_provenance(obj, original, code, start, record, relocs, nm):
    _, _, calls, literal = LAYOUT["riscv64"]
    raw_calls = [site + 4 * i for i, site in enumerate(calls)]
    branches = {0x44: "R_RISCV_BRANCH", 0xA4: "R_RISCV_RVC_JUMP"}
    symbols = local_addresses(obj, nm)
    expected = {(literal, "R_RISCV_PCREL_HI20"), (literal + 4, "R_RISCV_PCREL_LO12_I")}
    expected |= {(off, "R_RISCV_RELAX") for off in (literal, literal + 4, *raw_calls)}
    expected |= {(off, "R_RISCV_CALL_PLT") for off in raw_calls}
    expected |= set(branches.items())
    targets = {(off, kind): dest for off, kind, dest in relocs}
    require(len(relocs) == len(expected) and targets.keys() == expected, f"{obj}: unexpected relocations")
    require(all(dest == "*ABS*" for (_, kind), dest in targets.items() if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected relaxation marker")
    require(symbols[targets[(literal, "R_RISCV_PCREL_HI20")].removesuffix("+0x28")] == record and
            targets[(literal, "R_RISCV_PCREL_HI20")].endswith("+0x28") and
            symbols[targets[(literal + 4, "R_RISCV_PCREL_LO12_I")]] == start + literal,
            f"{obj}: unexpected literal relocation targets")
    load = bytes.fromhex("970e0000938e0e00")
    require(original[literal:literal + 8] == load, f"{obj}: unexpected literal placeholder")
    restored = bytearray(code)
    restored[literal:literal + 8] = load

    def relaxed(off):
        return off - 4 * sum(site < off for site in raw_calls)

    for off, kind in branches.items():
        site = relaxed(off)
        dest, width, mask = pow_images.rv_local_target(code, site, kind)
        require(dest == relaxed(symbols[targets[(off, kind)]] - start), f"{obj}: wrong local branch target")
        raw_branch = original[off:off + width]
        require(int.from_bytes(raw_branch, "little") == int.from_bytes(code[site:site + width], "little") & ~mask,
                f"{obj}: unexpected branch placeholder")
        restored[site:site + width] = raw_branch
    call = bytes.fromhex("97000000e7800000")
    for off, site in reversed(list(zip(raw_calls, calls))):
        require(original[off:off + 8] == call and targets[(off, "R_RISCV_CALL_PLT")] == mul.LEAF,
                f"{obj}: unexpected call relocation")
        restored[site:site + 4] = call
    require(restored == original, f"{obj}: RISC-V bytes differ outside checked relocations")


def provenance(obj, os_name, isa, code, nm, objdump):
    _, size, calls, literal = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    text = bytes(object_text(objdump, obj, section))
    record = text.find(mul.CONSTANT)
    require(record >= 0 and record == text.rfind(mul.CONSTANT), f"{obj}: ambiguous scalar record")
    require(text[record + 40:record + 72] == pow_images.ONE, f"{obj}: incorrect Montgomery one")
    raw_size = size + (8 if isa == "riscv64" else 0)
    entry = pow_images.find_local(obj, ENTRY, nm, raw_size if os_name == "linux" else None)
    original = text[entry:entry + raw_size]
    relocs = mul.relocs_at(obj, entry, raw_size, section, objdump)
    if isa == "riscv64":
        require(text[entry + raw_size:entry + raw_size + 2] == bytes.fromhex("0100"),
                f"{obj}: compressed-return fetch suffix differs")
        riscv_provenance(obj, original, code, entry, record, relocs, nm)
        return
    expected = []
    restored = bytearray(code)
    kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
            ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
            ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
    for site in calls:
        if kind:
            expected.append((site + int(isa == "x86_64"), kind, mul.LEAF))
            placeholder = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
            require(original[site:site + len(placeholder)] == placeholder, f"{obj}: incorrect call placeholder")
            restored[site:site + len(placeholder)] = placeholder
        else:
            require(pow_images.call_target(original, entry, site, isa) == pow_images.find_local(obj, mul.LEAF, nm),
                    f"{obj}: incorrect resolved call")
    if (os_name, isa) == ("macos", "x86_64"):
        expected.append((literal + 3, "X86_64_RELOC_SIGNED", "_" + pow_images.PUBLIC))
        restored[literal + 3:literal + 7] = original[literal + 3:literal + 7]
    else:
        require(one_pointer(original, entry, literal, isa) == record + 40,
                f"{obj}: incorrect resolved Montgomery-one address")
    require(sorted(expected) == sorted(relocs) and restored == original,
            f"{obj}: object differs outside checked relocations")


def linked(path, os_name, isa, nm, objdump, mul_model):
    _, size, calls, literal = LAYOUT[isa]
    entry = pow_images.find_local(path, ENTRY, nm, size if os_name == "linux" else None)
    target = pow_images.find_local(path, mul.LEAF, nm, mul.LAYOUT[isa][1] if os_name == "linux" else None)
    code = pow_images.code_at(path, os_name, isa, entry, size, ENTRY)
    if isa == "riscv64":
        require(pow_images.code_at(path, os_name, isa, entry + size, 2, ENTRY) == bytes.fromhex("0100"),
                f"{path}: compressed-return fetch suffix differs")
    for site in calls:
        require(pow_images.call_target(code, entry, site, isa) == target, f"{path}: FrMul call target differs")
    address = one_pointer(code, entry, literal, isa)
    require(address == target + mul_model[1] + 40 and u64.r2_bytes(path, os_name, isa, address) == pow_images.ONE,
            f"{path}: linked Montgomery-one region differs")
    return code, (mul.chunks(path, entry, code, isa, objdump), target - entry, address - entry)


def image_source(models):
    output = ["namespace Crypto.Kzg.ShiftVals"]
    for isa, (prefix, _, sites, _) in LAYOUT.items():
        instructions, target, literal = models[isa]
        output += ["", f"def {prefix}MultiplyDelta : Int := {target}", f"def {prefix}OneOffset : Nat := {literal}",
                   f"def {prefix}ValueCall : Nat := {sites[0]}", f"def {prefix}PowerCall : Nat := {sites[1]}",
                   f"def {prefix}Instructions : List (Array UInt8) := [",
                   ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in chunk) + "]" for chunk in instructions),
                   "]"]
    return "\n".join(output + ["", "end Crypto.Kzg.ShiftVals", ""])


def verify(build, root, nm, objdump, lld, lld_link, ld64):
    callee, mul_models = mul.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / mul.IMAGE).read_text() == mul.image_source(mul_models), "checked child image differs")
    receipts, models = {}, {}
    with TemporaryDirectory(prefix="kzg-shift-linked-") as tmp:
        for target in callee:
            variant = "-sha" if target.endswith("-sha") else ""
            platform = target.removesuffix(variant) if variant else target
            os_name, isa = platform.split("-", 1)
            folder = build / platform
            member_name = "bls12381x.o" if variant and isa == "x86_64" else mul.MEMBER
            archive, obj = folder / f"libasm-crypto{variant}.a", folder / member_name
            raw, object_raw = archive.read_bytes(), obj.read_bytes()
            require(subprocess.check_output(["llvm-ar", "p", archive, member_name]) == object_raw, f"{target}: wrong archive member")
            exported = ("_" if os_name == "macos" else "") + pow_images.PUBLIC
            member = archive_binding(os_name, raw, object_raw, exported.encode(), member_name)
            tool = {"linux": lld, "windows": lld_link, "macos": ld64}[os_name]
            executable = Path(tmp) / target
            subprocess.run(pow_images.link_command(tool, os_name, isa, exported, executable, archive), check=True)
            code, model = linked(executable, os_name, isa, nm, objdump, mul_models[isa])
            provenance(obj, os_name, isa, code, nm, objdump)
            require(models.setdefault(isa, model) == model, f"{target}: wrapper image differs across operating systems")
            evidence = {"archive_member_entry": member, "archive_sha256": pow_images.digest(raw),
                        "object_sha256": pow_images.digest(object_raw),
                        "relink_sha256": pow_images.digest(executable.read_bytes()),
                        "instruction_sha256": pow_images.digest(code),
                        "literal_sha256": pow_images.digest(pow_images.ONE), "callee": callee[target],
                        "callers": caller_bindings(executable, os_name, isa, nm,
                            pow_images.find_local(executable, ENTRY, nm))}
            if os_name != "macos":
                runner = folder / (f"runner{variant}" + (".exe" if os_name == "windows" else ""))
                require(linked(runner, os_name, isa, nm, objdump, mul_models[isa])[1] == model,
                        f"{target}: shipped runner differs from the linked proof image")
                evidence["runner_callers"] = caller_bindings(runner, os_name, isa, nm,
                    pow_images.find_local(runner, ENTRY, nm))
                evidence["runner_sha256"] = pow_images.digest(runner.read_bytes())
            receipts[target] = evidence
    return receipts, models


def check(build, nm, root):
    receipts, models = verify(build, root, nm, "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    require((root / IMAGE).read_text() == image_source(models), "checked wrapper image differs")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    args = parser.parse_args()
    receipts, models = verify(args.build, args.root, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    actual = image_source(models)
    if args.derive_image:
        args.derive_image.write_text(actual)
    else:
        require((args.root / IMAGE).read_text() == actual, "checked wrapper image differs")
    print(json.dumps(receipts, indent=2, sort_keys=True))
