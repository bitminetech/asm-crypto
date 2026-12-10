#!/usr/bin/env python3
"""Exercise the input-first Fp2 sign function on Linux baseline and ADX objects."""
import argparse
import subprocess
import tempfile
from pathlib import Path
from test_bls_fp_canonical_standard_native import ROOT, P, RINV, limbs, globalize_elf_symbol

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--isa", choices=("x86_64", "arm64", "riscv64"), required=True)
    args = parser.parse_args()
    r = pow(RINV, -1, P)
    values = (0, 1, (P - 1) // 2, (P + 1) // 2, P - 1)
    rows = []
    for low in values:
        for high in values:
            a, b = low * r % P, high * r % P
            sign = int((high if high else low) > P // 2)
            rows.append("{{" + limbs(a) + "},{" + limbs(b) + "}," + str(sign) + "}")
    source = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_bls_fp2_sign_bit(const uint64_t *, uint64_t *);
struct row { uint64_t a[6], b[6], sign; };
static const struct row rows[] = { ROWS };
int main(void) {
  for (unsigned i=0;i<sizeof(rows)/sizeof(rows[0]);i++) {
    uint64_t input[12], bit=9;
    memcpy(input,rows[i].a,48); memcpy(input+6,rows[i].b,48);
    uint64_t status=crypto_bls_fp2_sign_bit(input,&bit);
    if (status || bit!=rows[i].sign) {
      fprintf(stderr,"Fp2 sign vector %u failed: status=%llu bit=%llu\n",i,(unsigned long long)status,(unsigned long long)bit); return 1;
    }
  }
  printf("PASS %zu Fp2 sign vectors\n",sizeof(rows)/sizeof(rows[0])); return 0;
}
""".replace("ROWS", ",\n".join(rows))
    profiles = [("libasm-crypto.a", "bls12381.o")]
    if args.isa == "x86_64": profiles.append(("libasm-crypto-sha.a", "bls12381x.o"))
    with tempfile.TemporaryDirectory(prefix="bls-fp2-sign-") as scratch:
        temp=Path(scratch); (temp/"test.c").write_text(source)
        for profile, member in profiles:
            archive=(ROOT/"build"/("linux-"+args.isa)/profile).resolve()
            subprocess.run(["ar","x",str(archive),member],cwd=temp,check=True)
            globalize_elf_symbol(temp/member,"crypto_bls_fp2_sign_bit")
            if args.isa == "x86_64":
                command=["cc","-Werror","-O2","-no-pie","test.c",member,str(archive),"-o","test"]; runner=["./test"]
            else:
                target,march,emu=(("aarch64-linux-gnu","-march=armv8-a","qemu-aarch64") if args.isa=="arm64" else ("riscv64-linux-gnu","-march=rv64gc","qemu-riscv64"))
                command=["clang","--target="+target,march,"-Werror","-O2","-static","-fuse-ld=lld","test.c",member,str(archive),"-o","test"]; runner=[emu,"./test"]
            subprocess.run(command,cwd=temp,check=True); subprocess.run(runner,cwd=temp,check=True)

if __name__ == "__main__": main()
