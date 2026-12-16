#!/usr/bin/env python3
"""Reject altered bounds, branches, stores, call sites and RISC-V fetch bytes."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_evaluate_linked_images as evaluation
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected, children):
    actual = evaluation.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump", children)
    evaluation.require(actual == expected, f"{path}: evaluation wrapper image differs")


# Byte positions preserve instruction lengths so these negative controls also
# exercise the decoded branch destinations and the individual child bindings.
OFFSETS = {
    "arm64": (137, 165, 177, 181, 209, 213, 325, 329, 317, 333, 393, 0),
    "x86_64": (149, 212, 245, 250, 306, 311, 495, 501, 477, 510, 618, 1),
    "riscv64": (99, 121, 127, 129, 153, 155, 259, 261, 253, 265, 307, 2),
}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, default=evaluation.ROOT / "build")
    cli.add_argument("--isa", choices=OFFSETS)
    args = cli.parse_args()
    artifacts = args.build / "verification" / "kzg-evaluate-artifacts.json"
    rows = json.loads(artifacts.read_text()) if artifacts.is_file() else evaluation.check(
        args.build, "llvm-nm", evaluation.ROOT)
    with TemporaryDirectory(prefix="kzg-evaluate-mutations-") as scratch:
        for isa, offsets in OFFSETS.items():
            if args.isa and args.isa != isa:
                continue
            for fast in ([False] if isa == "riscv64" else [False, True]):
                profile = isa + ("-sha" if fast else "")
                runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
                receipt = rows["linux-" + profile]
                children = receipt["children"]
                evaluation.require(evaluation.BINDER.sha256(runner.read_bytes()) == receipt["runner_sha256"],
                                 "mutation test requires the checked runner")
                model = evaluation.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump", children)
                entry = evaluation.find_local(runner, evaluation.LEAF, "llvm-nm", evaluation.SIZES[isa])
                labels = ("match branch", "matched result", "search limit", "search branch",
                          "factor limit", "factor branch", "sum limit", "sum branch",
                          "accumulator store", "exponent", "inverse width")
                changes = [(name, pos, "wrapper image differs")
                           for name, pos in zip(labels, offsets[:-1], strict=True)]
                changes.extend((f"{name} at {site}", site + offsets[-1], "unexpected KZG evaluation call targets")
                               for name, site in zip((evaluation.CHILDREN[i] for i in evaluation.ORDER), model[1], strict=True))
                changes.append(("inverse count", model[2][-1], "wrong inversion count"))
                changes.extend((child, off, f"called {child} differs from its verified image")
                               for child, off in zip(evaluation.CHILDREN, model[2][:-1], strict=True))
                if isa == "riscv64":
                    changes.append(("Sail fetch suffix", evaluation.SIZES[isa], "wrapper image differs"))
                changed = Path(scratch) / profile
                for name, index, reason in changes:
                    mutate_instruction(runner, changed, entry + index)
                    rejects(lambda: require_image(changed, isa, model, children), reason)
                    print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()
