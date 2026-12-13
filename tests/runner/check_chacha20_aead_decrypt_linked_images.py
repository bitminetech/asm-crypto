"""Bind ChaCha20-Poly1305 decryption and all reachable callees to their linked profiles."""
import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp6_neg_linked_images as linked
import check_chacha20_linked_images as chacha
import check_poly1305_linked_images as poly
from check_arm64_artifacts import require
from check_bls_fp_sub_standard_linked_images import elf_executable_bytes
from check_chacha20_xor_linked_images import PROFILES, inspect as inspect_xor
from check_poly1305_mac_linked_images import arm_calls, extract

EXPORT = poly.ROUTINES["decrypt"][0]
ROUTINES = ("decrypt", "init", "blocks", "emit")
CALL_ORDER = ("block", "init", "blocks", "blocks", "blocks", "emit", "xor")
STACK = {"arm64": 464, "x86_64": 360, "riscv64": 544}
RV_SUFFIX = bytes.fromhex("1300")


def model(root):
    source = (root / poly.IMAGE).read_text()
    chunks = poly.recorded_chunks(source)
    cipher = (root / chacha.IMAGE).read_text()
    cipher_chunks = chacha.recorded_chunks(cipher)
    result = {}
    for isa, (namespace, _, _) in poly.TARGETS.items():
        section = source.split(f"namespace {namespace}\n", 1)[1].split(f"end {namespace}", 1)[0]
        stream = cipher.split(f"namespace {namespace}\n", 1)[1].split(f"end {namespace}", 1)[0]
        offsets = {key: int(re.search(rf"^def {key}Offset : Nat := (0x[0-9a-f]+)$", section, re.M)[1], 16)
                   for key in ("encrypt", *ROUTINES)}
        entry_delta = offsets["decrypt"] - offsets["encrypt"]
        # Poly1305 image offsets are relative to the encryption symbol.
        stream_offset = int(re.search(r"^def xorOffset : Nat := (0x[0-9a-f]+)$", stream, re.M)[1], 16)
        result[isa] = {key: (offsets[key] - offsets["decrypt"], chunks[isa, key]) for key in ROUTINES}
        result[isa]["block"] = (poly.BLOCK_OFFSETS[isa] - entry_delta, cipher_chunks[isa, "block"])
        result[isa]["xor"] = (poly.BLOCK_OFFSETS[isa] + stream_offset - entry_delta, cipher_chunks[isa, "xor"])
    return result


def inspect(path, os_name, isa, nm, expected):
    addresses, bodies = {}, {}
    for key in ROUTINES:
        offset, instructions = expected[key]
        code = b"".join(instructions)
        address, raw = extract(path, os_name, isa, nm, key, len(code))
        require(address - addresses.get("decrypt", address) == offset,
                f"{path}: {key} load displacement differs")
        require(code == raw, f"{path}: linked {key} bytes differ")
        suffix = (bytes.fromhex("0100") if key == "decrypt" else RV_SUFFIX) if isa == "riscv64" else b""
        if suffix:
            require(elf_executable_bytes(path, address + len(code), len(suffix)) == suffix,
                    f"{path}: {key} return fetch suffix differs")
        addresses[key] = address
        bodies[key] = {"offset": offset, "bytes": len(code), "sha256": poly.sha256(raw),
                       "return_fetch_suffix": suffix.hex()}
    entry = addresses["decrypt"]
    xor, stream = inspect_xor(os_name, isa, path, nm, expected["xor"][1], expected["block"][1])
    block = xor + stream["block_delta"]
    require(xor - entry == expected["xor"][0] and block - entry == expected["block"][0],
            f"{path}: block or XOR load displacement differs")
    addresses.update(block=block, xor=xor)

    def direct(code, origin):
        return list(arm_calls(code, origin) if isa == "arm64" else linked.calls(code, origin, isa))

    branches = direct(expected["decrypt"][1], entry)
    require(tuple(target for _, target in branches) == tuple(addresses[key] for key in CALL_ORDER),
            f"{path}: incorrect linked decryption callee sequence")
    require(all(not direct(expected[key][1], addresses[key]) for key in ROUTINES[1:]),
            f"{path}: unexpected Poly1305 helper call")
    recorded_calls = [{"offset": site, "function": (poly.ROUTINES[key][0] if key in poly.ROUTINES else poly.CALLEES[key])}
                      for (site, _), key in zip(branches, CALL_ORDER)]
    return entry, {"routines": bodies, "xor_and_block": stream, "calls": recorded_calls,
                   "stack_bytes": STACK[isa], "writable_stack_bytes": STACK[isa] - (8 if isa == "x86_64" else 0)}


def check(build, nm, root):
    expected = model(root)
    records = {}
    with TemporaryDirectory(prefix="aead-decrypt-bind-") as scratch:
        for isa, (systems, variants) in PROFILES.items():
            for os_name in systems:
                target = f"{os_name}-{isa}"
                directory = build / target
                member = (directory / "chacha20.o").read_bytes()
                require(poly.sha256(member) == chacha.OBJECTS[target][1], f"{target}: unbound object")
                export = ("_" if os_name == "macos" else "") + EXPORT
                for variant in variants:
                    profile = target + variant
                    archive = directory / f"libasm-crypto{variant}.a"
                    data = archive.read_bytes()
                    index = poly.archive_binding(os_name, data, member, export.encode(), "chacha20.o")
                    probe = Path(scratch) / profile
                    local_archive = Path(scratch) / archive.name
                    local_archive.write_bytes(data)
                    linked.relink(isa, os_name, Path(local_archive.name), probe, export, "ld.lld", "lld-link",
                                  "ld64.lld", cwd=scratch)
                    addr, report = inspect(probe, os_name, isa, nm, expected[isa])
                    report.update(archive_member_offset=index, archive_sha256=poly.sha256(data),
                                  object_sha256=poly.sha256(member), relink_sha256=poly.sha256(probe.read_bytes()),
                                  relink_address=addr)
                    if os_name != "macos":
                        runner = directory / ("runner" + variant + (".exe" if os_name == "windows" else ""))
                        addr, actual = inspect(runner, os_name, isa, nm, expected[isa])
                        require(all(report[key] == value for key, value in actual.items()),
                                f"{runner}: linked decryption differs from archive relink")
                        report.update(runner_address=addr, runner_sha256=poly.sha256(runner.read_bytes()))
                    records[profile] = report
    require(len(records) == 13, "incomplete ChaCha20-Poly1305 decryption profiles")
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=poly.ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", poly.ROOT), indent=2, sort_keys=True))
