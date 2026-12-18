#!/usr/bin/env python3
"""Exercise calls, relocation records, return fetches and child images in both Miller steps."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_miller_linked_images as linked
from test_bls_fp2_mul_fp_standard_linked_images import position


def entry_address(step, path):
    return linked.find_local(path, "crypto_bls_miller_" + step, "llvm-nm")


def relocation(step, directory, folder, model):
    obj = folder / "bls12381.o"
    entry = entry_address(step, obj)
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
        linked.verify_object(step, altered, "linux", "riscv64", model, "llvm-nm", "llvm-objdump")
    except ValueError as exc:
        if "incorrect callable relocation" not in str(exc):
            raise
    else:
        raise ValueError("redirected call relocation accepted")


def check_profile(step, build, target, receipt):
    isa = target.removeprefix("linux-").removesuffix("-sha")
    folder = build / ("linux-" + isa)
    original = folder / ("runner-sha" if target.endswith("-sha") else "runner")
    children = {k: {"code_sha256": v} for k, v in receipt["callee_code_sha256"].items()}

    def inspect(path):
        return linked.inspect(step, path, "linux", isa, children, "llvm-nm", "llvm-objdump")

    model = inspect(original)
    code, sites, deltas, literals, parent, call = model
    if linked.BINDER.sha256(b"".join(code)) != receipt["code_sha256"]:
        raise ValueError(f"{target}: unexpected starting image")
    address = entry_address(step, original)
    tests = [("entry", 0), ("return", linked.SIZES[step][isa] - 1),
             ("incoming", parent + call + int(isa in ("x86_64", "riscv64")))]
    tests += [(f"call {i}", site + int(isa in ("x86_64", "riscv64"))) for i, site in enumerate(sites)]
    tests += [(module.LEAF, offset) for module, offset in zip(linked.CHILDREN[step], deltas, strict=True)]
    if literals:
        tests.append(("one", literals[0][1] + (0 if isa == "x86_64" else linked.ONE_OFFSET)))
    if isa == "riscv64":
        tests.append(("return suffix", linked.SIZES[step][isa]))
    with TemporaryDirectory(prefix="miller-step-linked-") as d:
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
            relocation(step, directory, folder, model)
    return f"{target}: {len(tests) + int(isa == 'riscv64')} corruptions rejected"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=linked.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=linked.ROOT)
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--step", choices=tuple(linked.ORDER), required=True)
    args = parser.parse_args()
    reports = (json.loads(args.artifacts.read_text()) if args.artifacts else
               linked.check(args.step, args.build, "llvm-nm", args.source_root))
    targets = ["linux-" + name for name in ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for line in pool.map(lambda t: check_profile(args.step, args.build, t, reports[t]), targets):
            print(line)


if __name__ == "__main__":
    main()
