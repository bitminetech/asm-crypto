"""Require the binder to reject edits to each private point lift setup and target."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_secp256k1_projective_linked_images import SITES, validate


def check(build):
    def verify(item):
        isa, sites = item
        path = build / ("linux-" + isa) / "runner"
        lines = subprocess.check_output(["llvm-nm", "-n", path], text=True).splitlines()
        entry, = [int(line.split()[0], 16) for line in lines if line.endswith(" crypto_secp256k1_lift_x")]
        prefix = elf_executable_bytes(path, entry + sites[0][0], -sites[0][0])
        if validate("lift_x", isa, prefix) != 3:
            raise ValueError(f"{isa}: unexpected number of point lift sites")
        for offset, setup in sites:
            call = offset + len(bytes.fromhex(setup))
            for i in (offset, call + (1 if isa == "x86_64" else 3)):
                changed = bytearray(prefix)
                changed[i] ^= 1
                try:
                    validate("lift_x", isa, changed)
                except ValueError:
                    continue
                raise ValueError(f"{isa}: accepted mutation at {i}")
        return f"{isa}: rejected {len(sites)} setup and {len(sites)} target mutations"

    with ThreadPoolExecutor(max_workers=3) as pool:
        for outcome in pool.map(verify, sorted(SITES["lift_x"].items())):
            print(outcome)


if __name__ == "__main__":
    check(Path(sys.argv[1] if len(sys.argv) > 1 else "build"))
