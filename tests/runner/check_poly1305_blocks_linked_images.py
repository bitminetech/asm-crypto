#!/usr/bin/env python3
"""Bind the object-local Poly1305 blocks routine in every linked profile."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp6_neg_linked_images as linked
from check_bls_fp_sub_standard_linked_images import elf_executable_bytes
import check_poly1305_linked_images as poly
from check_arm64_artifacts import require

ROOT = poly.ROOT
LEAF = "crypto_poly1305_blocks"
EXPORTED = "crypto_poly1305_mac"
RV_SUFFIX = bytes.fromhex("1300")
STACK = {"arm64": 16, "riscv64": 32, "x86_64": 80}
CALL_SITES = {
    "arm64": {"mac": [0x5C, 0xB0], "encrypt": [0xB4, 0xD4, 0x100], "decrypt": [0xA4, 0xC4, 0xF0]},
    "riscv64": {"mac": [0x44, 0x88], "encrypt": [0x80, 0x92, 0xAC], "decrypt": [0x78, 0x8A, 0xA4]},
    "x86_64": {"mac": [0x4A, 0xAC], "encrypt": [0xAB, 0xD1, 0x10F], "decrypt": [0x9F, 0xC5, 0x103]},
}


def inspect(path, os_name, isa, nm, model):
    instructions = model[isa, 'blocks']
    code = b"".join(instructions)
    suffix = RV_SUFFIX if isa == "riscv64" else b""
    entry, actual = linked.region(os_name, path, isa, LEAF, len(code), nm)
    require(actual == code, f"{path}: blocks routine bytes or return fetch suffix differ")
    if suffix:
        require(elf_executable_bytes(path, entry + len(code), len(suffix)) == suffix,
                f"{path}: unexpected RISC-V return fetch suffix")
    callers = {}
    for name in ("mac", "encrypt", "decrypt"):
        caller = poly.ROUTINES[name][0]
        size = poly.TARGETS[isa][2][list(poly.ROUTINES).index(name)]
        if os_name == "linux":
            _, machine, _ = poly.TARGETS[isa]
            origin, raw = poly.read_images(path, nm, machine, 0, 0, {name: (caller, "T")},
                                           extended={name: (size, size)})[name]
        else:
            symbol = ("_" if os_name == "macos" else "") + caller
            entries = [int(fields[0], 16) for fields in
                       (line.split() for line in subprocess.check_output([nm, path], text=True).splitlines())
                       if len(fields) == 3 and fields[1:] == ["T", symbol]]
            require(len(entries) == 1, f"{path}: cannot resolve {symbol}")
            origin = entries[0]
            reader = linked.BINDER.macho_code_at if os_name == "macos" else linked.BINDER.pe_code_at
            raw = reader(path, isa, origin, size, leaf=caller)
        code_chunks = []
        offset = 0
        for instruction in model[isa, name]:
            code_chunks.append(raw[offset:offset + len(instruction)])
            offset += len(instruction)
        require(offset == len(raw), f"{path}: caller length differs")
        require(code_chunks == model[isa, name], f"{path}: {caller} instruction bytes differ")
        if isa == "arm64":
            candidates = []
            for index, instruction in enumerate(code_chunks):
                word = int.from_bytes(instruction, "little")
                if word >> 26 == 0x25:
                    displacement = ((word & 0x3ffffff) ^ 0x2000000) - 0x2000000
                    candidates.append((4 * index, origin + 4 * (index + displacement)))
        else:
            candidates = linked.calls(code_chunks, origin, isa)
        sites = [site for site, target in candidates if target == entry]
        require(sites == CALL_SITES[isa][name], f"{path}: incorrect {caller} blocks routine call sites")
        callers[name] = sites
    return {"length": len(code), "instruction_count": len(instructions), "stack_bytes": STACK[isa],
            "writable_stack_bytes": STACK[isa] - (8 if isa == "x86_64" else 0),
            "code_sha256": poly.sha256(code), "return_fetch_suffix": suffix.hex(), "caller_sites": callers}


def check(build, nm, root):
    baseline = poly.check(build, nm, root)
    model = poly.recorded_chunks((root / poly.IMAGE).read_text())
    result = {}
    with TemporaryDirectory() as temporary:
        for target in baseline:
            os_name, isa = target.split("-", 1)
            directory = build / target
            member_path = directory / "chacha20.o"
            member = member_path.read_bytes()
            for variant in ("", "-sha"):
                if variant and isa == "riscv64":
                    continue
                profile = target + variant
                archive = directory / f"libasm-crypto{variant}.a"
                archive_bytes = archive.read_bytes()
                exported = ("_" if os_name == "macos" else "") + EXPORTED
                index = poly.archive_binding(os_name, archive_bytes, member, exported.encode(), member_path.name)
                probe = Path(temporary) / profile
                staged_archive = Path(temporary) / archive.name
                staged_archive.write_bytes(archive_bytes)
                linked.relink(isa, os_name, Path(staged_archive.name), probe, exported,
                              "ld.lld", "lld-link", "ld64.lld", cwd=temporary)
                report = inspect(probe, os_name, isa, nm, model)
                report.update(archive_member_entry=index, archive_sha256=poly.sha256(archive_bytes),
                              object_sha256=poly.sha256(member), relink_sha256=poly.sha256(probe.read_bytes()))
                if os_name != "macos":
                    runner = directory / ("runner" + variant + (".exe" if os_name == "windows" else ""))
                    actual = inspect(runner, os_name, isa, nm, model)
                    require(all(report[key] == value for key, value in actual.items()), f"{runner}: blocks routine differs from relink")
                    report["runner_sha256"] = poly.sha256(runner.read_bytes())
                result[profile] = report
    require(len(result) == 13, "incomplete Poly1305 blocks profiles")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT), indent=2, sort_keys=True))
