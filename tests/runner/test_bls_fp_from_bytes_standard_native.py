#!/usr/bin/env python3
"""Exercise the staged private parser against boundary and random byte strings."""
import argparse
import random
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)

def cbytes(data):
    return ",".join(str(x) for x in data)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--isa", choices=("x86_64", "arm64", "riscv64"), default="x86_64")
    args = parser.parse_args()
    rng = random.Random(0xb15f00d)
    values = [0, 1, P-1, P, P+1, 2**384-1] + [rng.getrandbits(384) for _ in range(100)] + [rng.randrange(P) for _ in range(100)]
    rows = ",\n".join("{{" + cbytes(n.to_bytes(48, "big")) + "},{" + cbytes((n * 2**384 % P).to_bytes(48, "little")) + "}," + str(int(n >= P)) + "}" for n in values)
    source = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern const unsigned char crypto_kzg_recover_cells_and_kzg_proofs[];
typedef uint64_t (*parser_fn)(const unsigned char *, unsigned char *);
struct test { unsigned char input[48], expected[48]; int invalid; };
static const struct test tests[] = { ROWS };
int main(void) {
  for (unsigned i = 0; i < sizeof(tests)/sizeof(tests[0]); ++i) {
    _Alignas(8) unsigned char input[48], output[64], before[64];
    memcpy(input, tests[i].input, 48); memset(output, 0xa5, sizeof(output)); memcpy(before, output, sizeof(output));
    parser_fn parser = (parser_fn)(crypto_kzg_recover_cells_and_kzg_proofs + ENTRY_OFFSET);
    uint64_t status = parser(input, output+8);
    if (status != (tests[i].invalid ? 10 : 0) || memcmp(input, tests[i].input, 48) ||
        memcmp(output, before, 8) || memcmp(output+56, before+56, 8) ||
        memcmp(output+8, tests[i].invalid ? before+8 : tests[i].expected, 48)) {
      fprintf(stderr, "vector %u failed, status %llu\n", i, (unsigned long long)status); return 1;
    }
  }
  printf("PASS %zu direct vectors\n", sizeof(tests)/sizeof(tests[0])); return 0;
}
""".replace("ROWS", rows)
    with tempfile.TemporaryDirectory(prefix="bls-fp-from-bytes-") as scratch:
        temp = Path(scratch)
        (temp / "test.c").write_text(source)
        profiles = [("libasm-crypto.a", "bls12381.o")]
        if args.isa != "riscv64":
            profiles.append(("libasm-crypto-sha.a", "bls12381x.o" if args.isa == "x86_64" else "bls12381.o"))
        for profile, member in profiles:
            archive = (args.build / ("linux-" + args.isa) / profile).resolve()
            subprocess.run(["ar", "x", str(archive), member], cwd=temp, check=True)
            symbols = {}
            for row in subprocess.check_output(["nm", "-an", member], cwd=temp, text=True).splitlines():
                parts = row.split()
                if len(parts) == 3 and parts[2] in ("crypto_bls_fp_from_bytes_standard", "crypto_kzg_recover_cells_and_kzg_proofs"):
                    symbols[parts[2]] = int(parts[0], 16)
            delta = symbols["crypto_bls_fp_from_bytes_standard"] - symbols["crypto_kzg_recover_cells_and_kzg_proofs"]
            if args.isa == "x86_64":
                compiler = ["cc"]
                emulator = []
            else:
                target = {"arm64": "aarch64-linux-gnu", "riscv64": "riscv64-linux-gnu"}[args.isa]
                compiler = ["clang", "--target=" + target, "--gcc-toolchain=/usr", "-fuse-ld=lld"]
                emulator = ["qemu-aarch64" if args.isa == "arm64" else "qemu-riscv64", "-L", "/usr/" + target]
            if args.isa == "riscv64":
                compiler += ["-Wl,--no-relax"]
            for attempt in range(5):
                subprocess.run(compiler + [f"-DENTRY_OFFSET={delta}", "-Werror", "-O2", "-no-pie", "test.c", member, str(archive), "-o", "test"], cwd=temp, check=True)
                linked = {}
                for row in subprocess.check_output(["nm", "-an", "test"], cwd=temp, text=True).splitlines():
                    parts = row.split()
                    if len(parts) == 3 and parts[2] in symbols:
                        linked[parts[2]] = int(parts[0], 16)
                actual = linked["crypto_bls_fp_from_bytes_standard"] - linked["crypto_kzg_recover_cells_and_kzg_proofs"]
                if actual == delta:
                    break
                delta = actual
            else:
                raise RuntimeError("linked parser offset did not converge")
            print(args.isa, profile, flush=True)
            subprocess.run(emulator + [str(temp / "test")], check=True)

if __name__ == "__main__":
    main()
