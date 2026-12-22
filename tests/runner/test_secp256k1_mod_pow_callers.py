"""Require the binder to reject edits to each private exponentiation setup and target."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_secp256k1_mod_pow_callers import P256_SITES, SITES, validate


def check(build, curve='secp256k1'):
    table = {'p256': P256_SITES, 'secp256k1': SITES}[curve]
    count = 3 if curve == 'p256' else 4
    for isa, sites in table.items():
        path = build / ("linux-" + isa) / "runner"
        lines = subprocess.check_output(["llvm-nm", "-n", path], text=True).splitlines()
        entry, = [int(line.split()[0], 16) for line in lines if line.endswith(f" crypto_{curve}_mod_pow")]
        prefix = elf_executable_bytes(path, entry + sites[0][0], -sites[0][0])
        if validate(isa, prefix, table) != count:
            raise ValueError(f"{isa}: unexpected number of exponentiation sites")
        for offset, setup in sites:
            call = offset + len(bytes.fromhex(setup))
            for i in (offset, call + (1 if isa == "x86_64" else 3)):
                changed = bytearray(prefix)
                changed[i] ^= 1
                try:
                    validate(isa, changed, table)
                except ValueError:
                    continue
                raise ValueError(f"{isa}: accepted mutation at {i}")
        print(f"{isa}: rejected {count} setup and {count} target mutations")


if __name__ == "__main__":
    check(Path(sys.argv[1] if len(sys.argv) > 1 else "build"), sys.argv[2] if len(sys.argv) > 2 else "secp256k1")
