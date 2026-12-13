"""Reject isolated changes to the encryption body, callees, literal and Sail fetch suffixes."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_chacha20_aead_encrypt_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position

BODY = ("entry", "short status", "capacity branch", "success status", "return")
CALLS = tuple(f"call {i + 1} {routine}" for i, routine in enumerate(image.CALL_ORDER))
LEAVES = tuple(f"{routine} entry" for routine in ("block", "xor", "init", "blocks", "emit"))
SUFFIXES = tuple(f"{routine} fetch suffix" for routine in ("encrypt", "init", "blocks", "emit", "block", "xor"))
CASES = {
    "arm64": BODY + CALLS + LEAVES,
    "x86_64": BODY + CALLS + LEAVES + ("stream literal",),
    "riscv64": BODY + CALLS + LEAVES + SUFFIXES,
}
STATUS = {"arm64": (0x34, 0x44, 0x144), "x86_64": (0x20, 0x31, 0x17E), "riscv64": (0x26, 0x34, 0xEC)}


def check(build, root):
    models = image.model(root)
    with TemporaryDirectory(prefix="aead-encrypt-mutations-") as scratch:
        for isa, cases in CASES.items():
            original = build / f"linux-{isa}" / "runner"
            expected = models[isa]
            base, report = image.inspect(original, "linux", isa, "llvm-nm", expected)
            short, branch, success = STATUS[isa]
            offsets = dict(zip(BODY, (0, short, branch, success, sum(map(len, expected["encrypt"][1][:-1])))))
            offsets.update((kind, detail["offset"]) for kind, detail in zip(CALLS, report["calls"]))
            for key, (offset, chunks) in expected.items():
                offsets[f"{key} entry"] = offset
                offsets[f"{key} fetch suffix"] = offset + sum(map(len, chunks))
            if isa == "x86_64":
                offsets["stream literal"] = expected["block"][0] + image.chacha.CONSTANTS_OFFSET
            for kind in cases:
                data = bytearray(original.read_bytes())
                data[position(data, base + offsets[kind])] ^= 1
                candidate = Path(scratch) / (isa + "-" + kind.replace(" ", "-"))
                candidate.write_bytes(data)
                try:
                    image.inspect(candidate, "linux", isa, "llvm-nm", expected)
                except ValueError as error:
                    if not any(reason in str(error) for reason in ("differ", "incorrect Sail return fetch suffix")):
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
