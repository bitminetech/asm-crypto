#!/usr/bin/env python3
"""Exercise calls, relocation records, return fetches and child images in the public KZG blob verifier."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_verify_blob_kzg_proof_linked_images as linked
from test_bls_fp2_mul_fp_standard_linked_images import position


def entry_address(path, size):
    return linked.public_entry(path, "linux", "llvm-nm", size, linked.ENTRY)


def relocation(directory, folder, model):
    obj = folder / "bls12381.o"
    entry = entry_address(obj, linked.SIZES["riscv64"] + 4 * len(model[1]))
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
        raise ValueError("missing verification relocation")
    data[sites[0]:sites[0]+8] = data[sites[1]:sites[1]+8]
    altered = directory / "redirected.o"
    altered.write_bytes(data)
    try:
        linked.provenance(altered, "linux", "riscv64", b"".join(model[0]), model[3], "llvm-nm", "llvm-objdump")
    except ValueError as exc:
        if "unexpected verify-blob-kzg-proof relocation" not in str(exc):
            raise
    else:
        raise ValueError("redirected call relocation accepted")


def check_profile(build, target, receipt):
    isa = target.removeprefix("linux-").removesuffix("-sha")
    folder = build / ("linux-" + isa)
    original = folder / ("runner-sha" if target.endswith("-sha") else "runner")
    children = linked.images(linked.ROOT, isa, target.endswith("-sha"))
    if {name: linked.BINDER.sha256(image) for name, image in children.items()} != receipt["callee_code_sha256"]:
        raise ValueError(f"{target}: unexpected callee evidence")

    def inspect(path):
        return linked.inspect(path, "linux", isa, children, "llvm-nm", "llvm-objdump", receipt["callee_hash"]["runner"])

    model = inspect(original)
    code, sites, deltas, pools = model
    if linked.BINDER.sha256(b"".join(code)) != receipt["code_sha256"]:
        raise ValueError(f"{target}: unexpected starting image")
    address = entry_address(original, linked.SIZES[isa])
    tests = [("entry", 0), ("scratch check", sites[0]-21), ("settings", sites[-1]-11),
             ("point validator", deltas[0]), ("parser", deltas[1]), ("challenge", deltas[2]),
             ("evaluation", deltas[3]), ("pairing worker", deltas[5]), ("count", pools[0]),
             ("return", linked.SIZES[isa]-1)]
    if isa == "arm64":
        tests.append(("capacity", pools[1]))
    for name, site in zip(("commitment", "parse", "challenge", "evaluate", "proof", "verify"), sites, strict=True):
        tests.extend([(name + " call", site + (1 if isa == "x86_64" else 2)),
                      (name + " status", site + (5 if isa == "x86_64" else 4))])
    if isa == "riscv64":
        tests.append(("return suffix", linked.SIZES[isa]))
    with TemporaryDirectory(prefix="verify-linked-") as d:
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
                if label == "count" and "argument buffer" in str(exc):
                    continue
                if label == "capacity" and "challenge capacity" in str(exc):
                    continue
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
