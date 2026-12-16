#!/usr/bin/env python3
"""Reject altered bounds, branches, stores, call sites and RISC-V fetch bytes."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_fft_linked_images as fft
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected, children):
    actual = fft.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump", children)
    fft.require(actual == expected, f"{path}: fft wrapper image differs")


# Byte positions preserve instruction lengths so these negative controls also
# exercise the decoded branch destinations and the individual child bindings.
OFFSETS = {
    "arm64": (61, 65, 73, 89, 117, 121, 133, 221, 233, 237, 253, 329, 0),
    "x86_64": (46, 52, 78, 94, 138, 143, 156, 282, 294, 306, 322, 441, 1),
    "riscv64": (55, 59, 65, 79, 99, 103, 115, 207, 217, 219, 233, 303, 2),
}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, default=fft.ROOT / "build")
    cli.add_argument("--isa", choices=OFFSETS)
    args = cli.parse_args()
    artifacts = args.build / "verification" / "kzg-fft-artifacts.json"
    rows = json.loads(artifacts.read_text()) if artifacts.is_file() else fft.check(
        args.build, "llvm-nm", fft.ROOT)
    with TemporaryDirectory(prefix="kzg-fft-mutations-") as scratch:
        for isa, offsets in OFFSETS.items():
            if args.isa and args.isa != isa:
                continue
            for fast in ([False] if isa == "riscv64" else [False, True]):
                profile = isa + ("-sha" if fast else "")
                runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
                receipt = rows["linux-" + profile]
                children = receipt["children"]
                fft.require(fft.BINDER.sha256(runner.read_bytes()) == receipt["runner_sha256"],
                                 "mutation test requires the checked runner")
                model = fft.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump", children)
                entry = fft.find_local(runner, fft.LEAF, "llvm-nm", fft.SIZES[isa])
                labels = ("stage count", "stage exit", "block index", "pair offset",
                          "root index", "root direction", "inverse mask", "pair loop",
                          "stage loop", "scale branch", "half scale", "scale loop")
                changes = [(name, pos, "wrapper image differs")
                           for name, pos in zip(labels, offsets[:-1], strict=True)]
                changes.extend((f"{name} at {site}", site + offsets[-1], "unexpected KZG FFT call targets")
                               for name, site in zip((fft.CHILDREN[i] for i in fft.ORDER), model[1], strict=True))
                changes.append(("entry stride", model[2][-1], "wrong entry stride"))
                changes.extend((child, off, f"called {child} differs from its verified image")
                               for child, off in zip(fft.CHILDREN, model[2][:-1], strict=True))
                if isa == "riscv64":
                    changes.append(("Sail fetch suffix", fft.SIZES[isa], "wrapper image differs"))
                changed = Path(scratch) / profile
                for name, index, reason in changes:
                    mutate_instruction(runner, changed, entry + index)
                    rejects(lambda: require_image(changed, isa, model, children), reason)
                    print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()
