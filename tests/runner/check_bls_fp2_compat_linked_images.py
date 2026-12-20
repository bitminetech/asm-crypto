#!/usr/bin/env python3
"""Bind output-first Fp2 routines and their reachable scalar code on 13 builds."""
import argparse
import importlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_bls_fp2_add_linked_images as linked

OPERATIONS = ("add", "sub", "mul_nr")


def check(op, build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld"):
    if op not in OPERATIONS:
        raise ValueError(op)
    wrapper = importlib.import_module(f"check_bls_fp2_{op}_linked_images")
    tools = (nm, objdump, lld, lld_link, ld64)
    receipts, models, parents = wrapper.verify(build, *tools)
    stem = Path(wrapper.MODEL).stem.removesuffix("Image")
    model = root / "lean" / "Models" / f"{stem}CompatImage.lean"
    expected = wrapper.image_source(models).replace(f"Crypto.{stem}", f"Crypto.{stem}Compat")
    require(model.read_text() == expected,
            f"{wrapper.LEAF}: linked wrapper differs from Lean")
    children = wrapper.CALLEES if op == "mul_nr" else (wrapper.add,)
    images = parents if op == "mul_nr" else (parents,)
    for child, image in zip(children, images):
        require((root / child.IMAGE).read_text() == child.image_source(image),
                f"{child.LEAF}: scalar image differs from Lean")

    # The accelerated archives have different members. Recheck scalar object
    # relocations, modulus tables and production runners before sharing a proof.
    bindings = {}
    for child, image in zip(children, images):
        reports, accelerated = child.verify(build, *tools, accelerated=True)
        for isa in ("arm64", "x86_64"):
            require(accelerated[isa] == image[isa], f"{child.LEAF}: accelerated image differs")
        bindings[child.LEAF] = reports

    binder = wrapper.BINDER
    with TemporaryDirectory() as temp:
        for target in tuple(receipts):
            os_name, isa = target.split("-", 1)
            if isa == "riscv64":
                continue
            name = target + "-sha"
            directory = build / target
            obj = directory / ("bls12381x.o" if isa == "x86_64" else "bls12381.o")
            archive = directory / "libasm-crypto-sha.a"
            export = ("_" if os_name == "macos" else "") + children[0].EXPORTED
            probe = Path(temp) / name
            linked.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
            parent = parents if op == "mul_nr" else parents[isa]
            model = wrapper.inspect(probe, os_name, isa, parent, nm, objdump)
            require(model == models[isa], f"{name}: wrapper or reference offsets differ")
            code, sites, offsets = model
            wrapper.object_provenance(obj, os_name, isa, code, sites, nm, objdump)
            report = {
                "archive_sha256": binder.sha256(archive.read_bytes()),
                "object_sha256": binder.sha256(obj.read_bytes()),
                "relink_sha256": binder.sha256(probe.read_bytes()),
                "code_sha256": binder.sha256(b"".join(code)),
                "reference_offsets": sites,
                "reference_delta": offsets,
                "scalar_bindings": {leaf: rows[target] for leaf, rows in bindings.items()},
            }
            if os_name != "macos":
                runner = directory / ("runner-sha.exe" if os_name == "windows" else "runner-sha")
                require(wrapper.inspect(runner, os_name, isa, parent, nm, objdump) == model,
                        f"{name}: runner differs from relink")
                report["runner_sha256"] = binder.sha256(runner.read_bytes())
            receipts[name] = report
    require(len(receipts) == 13, f"{wrapper.LEAF}: incomplete target set")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", choices=OPERATIONS)
    args = parser.parse_args()
    print(json.dumps(check(args.op, ROOT / "build", "llvm-nm", ROOT), indent=2, sort_keys=True))
