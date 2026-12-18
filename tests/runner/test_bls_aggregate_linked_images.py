#!/usr/bin/env python3
"""Exercise calls, relocation records, return fetches and child images in signature aggregation."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_aggregate_linked_images as linked
from test_bls_fp2_mul_fp_standard_linked_images import position


def relocation(directory, folder, model):
    obj = folder / "bls12381.o"
    entry = linked.object_entry(obj, "llvm-nm")
    data = bytearray(obj.read_bytes())
    header = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    first = entry + model[1][0]
    last = entry + model[1][-1] + 4 * (len(model[1]) - 1)
    sites = []
    for index in range(header[11]):
        section = header[5] + index * header[10]
        _, kind, _, _, offset, size, _, _, _, stride = struct.unpack_from("<IIQQQQIIQQ", data, section)
        if kind == 4:
            for pos in range(offset, offset + size, stride):
                relative, info, _ = struct.unpack_from("<QQq", data, pos)
                if relative in (first, last) and info & 0xffffffff == 19:
                    sites.append(pos + 8)
    if len(sites) != 2:
        raise ValueError("missing first or last call relocation")
    data[sites[0]:sites[0]+8] = data[sites[1]:sites[1]+8]
    altered = directory / "redirected.o"
    altered.write_bytes(data)
    try:
        linked.verify_object(altered, "linux", "riscv64", model, "llvm-nm", "llvm-objdump")
    except ValueError as exc:
        if "incorrect callable relocation" not in str(exc):
            raise
    else:
        raise ValueError("redirected call relocation accepted")


def check_profile(build, target, receipt):
    isa = target.removeprefix("linux-").removesuffix("-sha")
    folder = build / ("linux-" + isa)
    original = folder / ("runner-sha" if target.endswith("-sha") else "runner")
    children = [{"code_sha256": receipt["callee_code_sha256"][name]} for name in linked.CHILDREN]

    def inspect(path):
        return linked.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump", children)

    model = inspect(original)
    code, sites, deltas, literals, _ = model
    if linked.BINDER.sha256(b"".join(code)) != receipt["code_sha256"]:
        raise ValueError(f"{target}: unexpected starting image")
    address = linked.entry_region(original, "linux", isa, "llvm-nm")[0]
    empty, invalid, repeat = {"x86_64": (36, 375, 406), "arm64": (45, 201, 241),
                              "riscv64": (71, 195, 219)}[isa]
    tests = [("entry", 0), ("return", linked.SIZES[isa] - 1), ("empty", empty),
             ("invalid", invalid), ("repeat", repeat)]
    tests += [(f"call {i}", site + int(isa in ("x86_64", "riscv64"))) for i, site in enumerate(sites)]
    tests += [(name, offset) for name, offset in zip(linked.CHILDREN, deltas, strict=True)]
    tests += [("literal", site + {"x86_64": 3, "arm64": 1, "riscv64": 7}[isa]) for site, _ in literals]
    if literals:
        tests.append(("one", literals[0][1] + (0 if isa == "x86_64" else linked.ONE_OFFSET)))
    if isa == "riscv64":
        tests.append(("return suffix", linked.SIZES[isa]))
    with TemporaryDirectory(prefix="aggregate-linked-") as d:
        directory = Path(d)
        data = original.read_bytes()
        altered = directory / original.name
        for label, delta in tests:
            probe = bytearray(data)
            probe[position(data, address + delta)] ^= 1
            altered.write_bytes(probe)
            try:
                if inspect(altered) == model:
                    raise AssertionError(f"{target}: accepted corrupted {label}")
            except ValueError as exc:
                if not str(exc).startswith(f"{altered}: "):
                    raise
        if isa == "riscv64":
            relocation(directory, folder, model)
    return f"{target}: {len(tests) + int(isa == 'riscv64')} corruptions rejected"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=linked.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=linked.ROOT)
    parser.add_argument("--artifacts", type=Path)
    args = parser.parse_args()
    reports = (json.loads(args.artifacts.read_text()) if args.artifacts else
               linked.check(args.build, "llvm-nm", args.source_root))
    targets = ["linux-" + name for name in ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for line in pool.map(lambda t: check_profile(args.build, t, reports[t]), targets):
            print(line)


if __name__ == "__main__":
    main()
