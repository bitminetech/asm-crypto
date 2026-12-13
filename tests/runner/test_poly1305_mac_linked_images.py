"""Reject independent linked MAC entry, forwarding, helper and fetch suffix mutations."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_poly1305_mac_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position


def check(build, root):
    models = image.model((root / image.poly.IMAGE).read_text())
    with TemporaryDirectory(prefix="poly1305-mac-mutations-") as scratch:
        for isa, expected in models.items():
            original = build / f"linux-{isa}" / "runner"
            report = image.inspect(original, "linux", isa, "llvm-nm", expected)
            addresses = {}
            for key, (_, chunks) in expected.items():
                addresses[key], _ = image.extract(original, "linux", isa, "llvm-nm", key, sum(map(len, chunks)))
            mutations = [(key + "-entry", addresses[key], f"linked {key} bytes differ") for key in image.ROUTINES]
            for index, call in enumerate(report["calls"]):
                displacement = 1 if isa == "x86_64" else 0
                mutations.append((f"call-{index}", addresses["mac"] + call["offset"] + displacement,
                                  "linked mac bytes differ"))
            if isa == "riscv64":
                for key in image.ROUTINES:
                    mutations.append((f"{key}-fetch-suffix", addresses[key] + report["routines"][key]["bytes"],
                                      f"{key} return fetch suffix differs"))
            for kind, address, reason in mutations:
                content = bytearray(original.read_bytes())
                content[position(content, address)] ^= 1
                candidate = Path(scratch) / f"{isa}-{kind}"
                candidate.write_bytes(content)
                try:
                    image.inspect(candidate, "linux", isa, "llvm-nm", expected)
                except ValueError as error:
                    if reason not in str(error):
                        raise
                    print(f"PASS rejected {isa} {kind} mutation")
                else:
                    raise ValueError(f"{isa} {kind} mutation was accepted")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.poly.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.poly.ROOT)
    args = parser.parse_args()
    check(args.build, args.source_root)
