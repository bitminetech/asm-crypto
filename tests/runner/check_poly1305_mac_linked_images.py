"""Bind the Poly1305 MAC and its three callees to all thirteen linked profiles."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp6_neg_linked_images as linked
from check_bls_fp_sub_standard_linked_images import elf_executable_bytes
import check_poly1305_linked_images as poly
from check_arm64_artifacts import require

ROUTINES = ("mac", "init", "blocks", "emit")
EXPORT = poly.ROUTINES["mac"][0]
RV_SUFFIX = bytes.fromhex("1300")
STACK = {"arm64": 208, "riscv64": 240, "x86_64": 240}
TARGETS = {
    "arm64": (("macos", "windows", "linux"), ("", "-sha")),
    "x86_64": (("macos", "windows", "linux"), ("", "-sha")),
    "riscv64": (("linux",), ("",)),
}
CALL_ORDER = ("init", "blocks", "blocks", "emit")


def extract(path, os_name, isa, nm, key, size):
    name, kind = poly.ROUTINES[key]
    if os_name == "linux":
        machine = poly.TARGETS[isa][1]
        address, raw = poly.read_images(path, nm, machine, 0, 0, {key: (name, kind)},
                                        extended={key: (size, size)})[key]
        require(elf_executable_bytes(path, address, size) == raw, f"{path}: {name} is not in executable RAM")
        return address, raw
    if kind == "t":
        return linked.region(os_name, path, isa, name, size, nm)
    symbol = ("_" if os_name == "macos" else "") + name
    symbols = [int(fields[0], 16) for fields in
               (line.split() for line in subprocess.check_output([nm, path], text=True).splitlines())
               if len(fields) == 3 and fields[1:] == [kind, symbol]]
    require(len(symbols) == 1, f"{path}: expected one {symbol} export")
    reader = linked.BINDER.macho_code_at if os_name == "macos" else linked.BINDER.pe_code_at
    address = symbols[0]
    return address, reader(path, isa, address, size, leaf=name)


def arm_calls(instructions, address):
    for offset, instruction in enumerate(instructions):
        word = int.from_bytes(instruction, "little")
        if word >> 26 == 0x25:
            displacement = ((word & 0x3ffffff) ^ 0x2000000) - 0x2000000
            yield (4 * offset, address + 4 * (offset + displacement))


def inspect(path, os_name, isa, nm, expected):
    bodies, addresses = {}, {}
    for key, (offset, instructions) in expected.items():
        code = b"".join(instructions)
        address, raw = extract(path, os_name, isa, nm, key, len(code))
        require(code == raw, f"{path}: linked {key} bytes differ")
        suffix = RV_SUFFIX if isa == "riscv64" else b""
        if suffix:
            require(elf_executable_bytes(path, address + len(code), len(suffix)) == suffix,
                    f"{path}: {key} return fetch suffix differs")
        addresses[key] = address
        require(address - addresses["mac"] == offset, f"{path}: {key} load displacement differs")
        bodies[key] = {"offset": offset, "bytes": len(code), "sha256": poly.sha256(raw),
                       "return_fetch_suffix": suffix.hex()}
    get_calls = (lambda code, address: list(arm_calls(code, address))) if isa == "arm64" else (
        lambda code, address: linked.calls(code, address, isa))
    branches = get_calls(expected["mac"][1], addresses["mac"])
    require(tuple(target for _, target in branches) == tuple(addresses[key] for key in CALL_ORDER),
            f"{path}: incorrect linked MAC callee sequence")
    require(all(not get_calls(expected[key][1], addresses[key]) for key in ROUTINES[1:]),
            f"{path}: unexpected helper call")
    calls = [{"offset": site, "function": poly.ROUTINES[key][0]} for (site, _), key in zip(branches, CALL_ORDER)]
    return {"routines": bodies, "calls": calls, "stack_bytes": STACK[isa],
            "writable_stack_bytes": STACK[isa] - (8 if isa == "x86_64" else 0)}


def model(source):
    chunks = poly.recorded_chunks(source)
    result = {}
    for isa, (namespace, _, _) in poly.TARGETS.items():
        section = source.split(f"namespace {namespace}\n", 1)[1].split(f"end {namespace}", 1)[0]
        offsets = {key: int(re.search(rf"^def {key}Offset : Nat := (0x[0-9a-f]+)$", section, re.M)[1], 16)
                   for key in ROUTINES}
        result[isa] = {key: (offsets[key] - offsets["mac"], chunks[isa, key]) for key in ROUTINES}
    return result


def check(build, nm, root):
    provenance = poly.check(build, nm, root)
    expected = model((root / poly.IMAGE).read_text())
    result = {}
    with TemporaryDirectory(prefix="poly1305-mac-bind-") as scratch:
        for isa, (systems, variants) in TARGETS.items():
            for os_name in systems:
                target = f"{os_name}-{isa}"
                directory = build / target
                member = (directory / "chacha20.o").read_bytes()
                for variant in variants:
                    profile = target + variant
                    archive = directory / f"libasm-crypto{variant}.a"
                    data = archive.read_bytes()
                    export = ("_" if os_name == "macos" else "") + EXPORT
                    entry = poly.archive_binding(os_name, data, member, export.encode(), "chacha20.o")
                    require(poly.sha256(member) == provenance[target]["object_sha256"], f"{profile}: unbound object")
                    probe = Path(scratch) / profile
                    local_archive = Path(scratch) / archive.name
                    local_archive.write_bytes(data)
                    linked.relink(isa, os_name, Path(local_archive.name), probe, export, "ld.lld", "lld-link",
                                  "ld64.lld", cwd=scratch)
                    report = inspect(probe, os_name, isa, nm, expected[isa])
                    report.update(archive_entry=entry, archive_sha256=poly.sha256(data),
                                  object_sha256=poly.sha256(member), relink_sha256=poly.sha256(probe.read_bytes()))
                    if os_name != "macos":
                        runner = directory / ("runner" + variant + (".exe" if os_name == "windows" else ""))
                        actual = inspect(runner, os_name, isa, nm, expected[isa])
                        require(all(report[key] == value for key, value in actual.items()),
                                f"{runner}: linked MAC differs from archive relink")
                        report["runner_sha256"] = poly.sha256(runner.read_bytes())
                    result[profile] = report
    require(len(result) == 13, "incomplete Poly1305 MAC profiles")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=poly.ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", poly.ROOT), indent=2, sort_keys=True))
