"""Bind the ChaCha20 XOR wrapper and its linked ChaCha20 block call to thirteen linked profiles."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_chacha20_block_linked_images import inspect as inspect_block
from check_bls_fp6_neg_linked_images import BINDER, calls, region, relink
from check_bls_fp_sub_standard_linked_images import elf_executable_bytes
from check_chacha20_linked_images import IMAGE, ROOT, TARGETS, read_images, recorded_chunks, sha256
from check_poly1305_mac_linked_images import arm_calls
from check_x86_sha256_artifacts import archive_binding

SYMBOL = "crypto_chacha20_xor"
BLOCK = "crypto_chacha20_block"
LINK_ANCHOR = "crypto_chacha20_aead_encrypt"
STACK = {"x86_64": 128, "arm64": 208, "riscv64": 272}
RV_SUFFIX = bytes.fromhex("1300")
PROFILES = {
    "x86_64": (("linux", "windows", "macos"), ("", "-sha")),
    "arm64": (("linux", "windows", "macos"), ("", "-sha")),
    "riscv64": (("linux",), ("",)),
}


def executable_bytes(os_name, isa, path, entry, size):
    if os_name == "linux":
        return elf_executable_bytes(path, entry, size)
    read = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
    return read(path, isa, entry, size, leaf=SYMBOL)


def inspect(os_name, isa, path, nm, instructions, block_instructions):
    body = b"".join(instructions)
    if os_name == "linux":
        entry, raw = read_images(path, nm, TARGETS[isa][1], 0, 0, {"xor": (SYMBOL, "t")},
                                 extended={"xor": (len(body), len(body))})["xor"]
        require(executable_bytes(os_name, isa, path, entry, len(body)) == raw,
                f"{path}: {SYMBOL} lacks an executable load mapping")
    else:
        entry, raw = region(os_name, path, isa, SYMBOL, len(body), nm)
    require(entry % 16 == 0 and body == raw, f"{path}: linked ChaCha20 XOR differs from the model")
    child, block = inspect_block(os_name, isa, path, nm, block_instructions)
    branches = list(arm_calls(instructions, entry)) if isa == "arm64" else list(calls(instructions, entry, isa))
    require(len(branches) == 1, f"{path}: expected exactly one ChaCha20 block call site")
    site, target = branches[0]
    require(target == child, f"{path}: XOR call target differs from the linked block")
    result = {"code_bytes": len(body), "code_sha256": sha256(raw), "stack_bytes": STACK[isa],
              "call_offset": site, "block_delta": child - entry, "block": block}
    if isa == "riscv64":
        require(executable_bytes(os_name, isa, path, entry + len(body), len(RV_SUFFIX)) == RV_SUFFIX,
                f"{path}: incorrect Sail return fetch suffix")
        result["return_fetch_suffix"] = RV_SUFFIX.hex()
    return entry, result


def check(build, nm, root):
    chunks = recorded_chunks((root / IMAGE).read_text())
    profiles = {}
    with TemporaryDirectory(prefix="chacha20-xor-bind-") as scratch:
        for isa, (systems, variants) in PROFILES.items():
            for os_name in systems:
                target = f"{os_name}-{isa}"
                directory = build / target
                member = (directory / "chacha20.o").read_bytes()
                anchor = ("_" if os_name == "macos" else "") + LINK_ANCHOR
                for variant in variants:
                    profile = target + variant
                    archive = directory / f"libasm-crypto{variant}.a"
                    data = archive.read_bytes()
                    index = archive_binding(os_name, data, member, anchor.encode(), "chacha20.o")
                    probe = Path(scratch) / profile
                    local_archive = Path(scratch) / archive.name
                    local_archive.write_bytes(data)
                    relink(isa, os_name, Path(local_archive.name), probe, anchor, "ld.lld", "lld-link", "ld64.lld",
                           cwd=scratch)
                    entry, report = inspect(os_name, isa, probe, nm, chunks[isa, "xor"], chunks[isa, "block"])
                    report.update(relink_address=entry, relink_sha256=sha256(probe.read_bytes()),
                                  archive_member_offset=index, archive_sha256=sha256(data), object_sha256=sha256(member))
                    if os_name != "macos":
                        runner = directory / ("runner" + variant + (".exe" if os_name == "windows" else ""))
                        addr, actual = inspect(os_name, isa, runner, nm, chunks[isa, "xor"], chunks[isa, "block"])
                        require(all(report[key] == value for key, value in actual.items()),
                                f"{runner}: linked ChaCha20 XOR differs from archive relink")
                        report.update(runner_address=addr, runner_sha256=sha256(runner.read_bytes()))
                    profiles[profile] = report
    require(len(profiles) == 13, "incomplete ChaCha20 XOR profiles")
    return profiles


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT), indent=2, sort_keys=True))
