#!/usr/bin/env python3
"""Check that the linked instructions, caller bindings and Sail suffix are enforced."""

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_cell_indices_linked_images as binder
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=binder.ROOT / "build")
    args = parser.parse_args()
    source = (binder.ROOT / binder.IMAGE).read_text()
    with TemporaryDirectory(prefix="kzg-cell-indices-mutations-") as scratch:
        scratch = Path(scratch)
        for isa, count_width in (("x86_64", 3), ("arm64", 4), ("riscv64", 2)):
            namespace, size, _ = binder.TARGETS[isa]
            expected = binder.recorded(source, namespace, size)
            suffix = bytes.fromhex("0100") if isa == "riscv64" else b""
            for tag in (("",) if suffix else ("", "-sha")):
                profile = isa + tag
                runner = args.build / f"linux-{isa}" / f"runner{tag}"
                image = binder.inspect(runner, "linux", isa, "llvm-nm", expected, suffix)
                entry = image["entry_address"]
                caller = image["callers"][binder.CALLERS[0]]
                site = caller["entry_address"] + caller["call_offset"]
                _, setup = binder.CALL_SETUP[isa][0]
                mutations = [
                    ("count load", entry, "instructions differ from Lean"),
                    ("index scan", entry + count_width, "instructions differ from Lean"),
                    ("caller pointer setup", site - len(bytes.fromhex(setup)), "pointer argument setup differs"),
                    ("caller target", site + {"x86_64": 1, "arm64": 0, "riscv64": 2}[isa], "does not call"),
                ]
                if suffix:
                    mutations.append(("Sail fetch suffix", entry + size, "fetch suffix differs"))
                for label, offset, reason in mutations:
                    modified = scratch / "runner"
                    mutate_instruction(runner, modified, offset)
                    rejects(lambda: binder.inspect(modified, "linux", isa, "llvm-nm", expected, suffix), reason)
                    print(f"PASS rejected {profile} {label} mutation")


if __name__ == "__main__":
    main()
