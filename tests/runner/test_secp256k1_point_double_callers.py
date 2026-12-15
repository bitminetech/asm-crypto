"""Require the binder to reject edits to each private projective doubling setup and target."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_secp256k1_projective_linked_images import SITES, validate


def check(build):
    for isa, sites in sorted(SITES["double"].items()):
        path = build / ("linux-" + isa) / "runner"
        lines = subprocess.check_output(["llvm-nm", "-n", path], text=True).splitlines()
        entry, = [int(line.split()[0], 16) for line in lines if line.endswith(" crypto_secp256k1_point_double")]
        prefix = elf_executable_bytes(path, entry + sites[0][0], -sites[0][0])
        if validate("double", isa, prefix) != 1:
            raise ValueError(f"{isa}: unexpected number of projective doubling sites")
        for offset, setup in sites:
            call = offset + len(bytes.fromhex(setup))
            for i in (offset, call + (1 if isa == "x86_64" else 3)):
                changed = bytearray(prefix)
                changed[i] ^= 1
                try:
                    validate("double", isa, changed)
                except ValueError:
                    continue
                raise ValueError(f"{isa}: accepted mutation at {i}")
        print(f"{isa}: rejected 1 setup and 1 target mutations")


if __name__ == "__main__":
    check(Path(sys.argv[1] if len(sys.argv) > 1 else "build"))
