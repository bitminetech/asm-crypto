#!/usr/bin/env python3
"""Exercise all direct callers of the retired canonical ABI on real Linux objects."""
import argparse
import subprocess
import tempfile
from pathlib import Path
from test_bls_fp_canonical_standard_native import ROOT, P, RINV, limbs, vectors, globalize_elf_symbol


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--isa", choices=("x86_64", "arm64", "riscv64"), required=True)
    args = parser.parse_args()
    cases = vectors()
    r = pow(RINV, -1, P)
    cases += [(x * r % P, x) for x in ((P - 1) // 2, (P + 1) // 2)]
    rows = []
    pairs = list(zip(cases, cases[1:] + cases[:1]))
    pairs += [((0, 0), (value * r % P, value)) for value in (0, 1, 2)]
    for (a, x), (b, y) in pairs:
        be = ",".join(str(z) for z in x.to_bytes(48, "big"))
        sign = int(x > P - x)
        sgn = (x & 1) | (int(x == 0) & (y & 1))
        rows.append("{{" + limbs(a) + "},{" + limbs(b) + "},{" + be + "}," + str(sign) + "," + str(sgn) + "}")
    source = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_bls_fp_to_bytes(const uint64_t *, uint8_t *);
extern uint64_t crypto_bls_fp_sign_bit(const uint64_t *, uint64_t *);
extern uint64_t crypto_bls_fp2_sgn0(const uint64_t *, uint64_t *);
struct row { uint64_t a[6], b[6]; uint8_t bytes[48]; uint64_t sign, sgn; };
static const struct row rows[] = { ROWS };
int main(void) {
  for (unsigned i=0;i<sizeof(rows)/sizeof(rows[0]);i++) {
    uint8_t out[48]; uint64_t sign=9, fp2[12];
    uint64_t sgn_guard[] = {0xa1, 9, 0xb2};
    memcpy(fp2,rows[i].a,48); memcpy(fp2+6,rows[i].b,48);
    uint64_t bytes_status = crypto_bls_fp_to_bytes(rows[i].a, out);
    uint64_t sign_status = crypto_bls_fp_sign_bit(rows[i].a, &sign);
    if (crypto_bls_fp2_sgn0(fp2, &sgn_guard[1]) != 0) return 4;
    if (sgn_guard[0] != 0xa1 || sgn_guard[2] != 0xb2 ||
        memcmp(fp2, rows[i].a, 48) || memcmp(fp2 + 6, rows[i].b, 48)) return 5;
    uint64_t sgn = sgn_guard[1];
    if (bytes_status || sign_status || memcmp(out,rows[i].bytes,48) || sign!=rows[i].sign || sgn!=rows[i].sgn) {
      fprintf(stderr,"caller vector %u failed: sign=%llu sgn=%llu\n",i,(unsigned long long)sign,(unsigned long long)sgn); return 1;
    }
  }
  printf("PASS %zu direct-caller vectors\n",sizeof(rows)/sizeof(rows[0])); return 0;
}
""".replace("ROWS", ",\n".join(rows))
    profiles = [("libasm-crypto.a", "bls12381.o")]
    if args.isa == "x86_64":
        profiles.append(("libasm-crypto-sha.a", "bls12381x.o"))
    elif args.isa == "arm64":
        profiles.append(("libasm-crypto-sha.a", "bls12381.o"))
    with tempfile.TemporaryDirectory(prefix="bls-canonical-callers-") as scratch:
        temp=Path(scratch); (temp/"test.c").write_text(source)
        for profile, member in profiles:
            archive=(ROOT/"build"/("linux-"+args.isa)/profile).resolve()
            subprocess.run(["ar","x",str(archive),member],cwd=temp,check=True)
            for symbol in ("crypto_bls_fp_to_bytes", "crypto_bls_fp_sign_bit", "crypto_bls_fp2_sgn0"):
                globalize_elf_symbol(temp/member,symbol)
            if args.isa == "x86_64":
                command=["cc","-Werror","-O2","-no-pie","test.c",member,str(archive),"-o","test"]; runner=["./test"]
            else:
                target,march,emu=(("aarch64-linux-gnu","-march=armv8-a","qemu-aarch64") if args.isa=="arm64" else ("riscv64-linux-gnu","-march=rv64gc","qemu-riscv64"))
                command=["clang","--target="+target,march,"-Werror","-O2","-static","-fuse-ld=lld","test.c",member,str(archive),"-o","test"]; runner=[emu,"./test"]
            subprocess.run(command,cwd=temp,check=True); subprocess.run(runner,cwd=temp,check=True)

if __name__ == "__main__":
    main()
