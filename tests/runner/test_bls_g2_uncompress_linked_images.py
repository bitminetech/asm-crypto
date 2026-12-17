#!/usr/bin/env python3
"""Exercise call, literal, fetch and instruction checks on G2 uncompression."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g2_uncompress_linked_images as linked
from test_bls_fp2_mul_fp_standard_linked_images import position


def relocation(directory, folder, model):
    obj = folder / "bls12381.o"
    entry = linked.find_local(obj, linked.ENTRY, "llvm-nm", linked.SIZES["riscv64"] + 4 * len(model[1]))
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
        raise ValueError("missing parser or negation relocation")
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
    children = {name: {"code_sha256": digest} for name, digest in receipt["callee_code_sha256"].items()}

    def inspect(path):
        return linked.inspect(path, "linux", isa, children, "llvm-nm", "llvm-objdump")

    model = inspect(original)
    code, sites, deltas, literals = model
    if linked.BINDER.sha256(b"".join(code)) != receipt["code_sha256"]:
        raise ValueError(f"{target}: unexpected starting image")
    address = linked.find_local(original, linked.ENTRY, "llvm-nm", linked.SIZES[isa])
    tests = [("wrapper", 0)]
    tests += [(f"call {i}", site + (1 if isa in ("x86_64", "riscv64") else 0)) for i, site in enumerate(sites)]
    tests += [(child.LEAF, delta) for child, delta in zip(linked.CHILDREN, deltas, strict=True)]
    tests += [("one", literals[0][1] + (0 if isa == "x86_64" else linked.ONE_OFFSET)),
              ("twist real", literals[2][1]), ("twist imaginary", literals[2][1] + 48)]
    if isa == "riscv64":
        tests.append(("return suffix", linked.SIZES[isa]))
    with TemporaryDirectory(prefix="g2-uncompress-linked-") as d:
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
