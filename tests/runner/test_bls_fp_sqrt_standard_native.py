#!/usr/bin/env python3
"""Directly test the input-first square-root entry in the Linux archives."""
import argparse
import hashlib
import random
import subprocess
import tempfile
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_fp_pow_standard_native import P, RINV, globalize_elf_symbol, limbs

ROOT = Path(__file__).resolve().parents[2]
R = 2**384 % P

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--isa", choices=("x86_64", "arm64", "riscv64"), default="x86_64")
    args = parser.parse_args()
    rng = random.Random(0xb15f5a7)
    inputs = [0, 1, R, P-1] + [rng.randrange(P) for _ in range(48)]
    rows = []
    for a in inputs:
        root = pow(a * RINV % P, (P+1)//4, P) * R % P
        valid = (root * root * RINV) % P == a
        rows.append("{{" + limbs(a) + "},{" + limbs(root) + "}," + str(int(valid)) + "}")
    source = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_bls_fp_sqrt(const uint64_t *, uint64_t *);
struct test { uint64_t a[6], expected[6]; int valid; };
static const struct test tests[] = { ROWS };
int main(void) {
  for (unsigned i=0; i<sizeof(tests)/sizeof(tests[0]); ++i) {
    uint64_t a[6], out[8] = {0xcafebabedeadbeefULL,1,2,3,4,5,6,0x0123456789abcdefULL};
    uint64_t before[8]; memcpy(a,tests[i].a,sizeof(a)); memcpy(before,out,sizeof(out));
    uint64_t status = crypto_bls_fp_sqrt(a,out+1);
    if (status != (tests[i].valid ? 0 : 10) ||
        (tests[i].valid ? memcmp(out+1,tests[i].expected,sizeof(a)) : memcmp(out+1,before+1,sizeof(a))) ||
        memcmp(a,tests[i].a,sizeof(a)) || out[0]!=before[0] || out[7]!=before[7]) {
      fprintf(stderr,"vector %u failed, status %llu\n",i,(unsigned long long)status); return 1;
    }
  }
  printf("PASS %zu direct square-root vectors\n",sizeof(tests)/sizeof(tests[0])); return 0;
}
""".replace("ROWS", ",\n".join(rows))
    with tempfile.TemporaryDirectory(prefix="bls-fp-sqrt-") as tmp:
        temp=Path(tmp); (temp/"test.c").write_text(source)
        profiles=[("libasm-crypto.a","bls12381.o")]
        if args.isa == "x86_64": profiles.append(("libasm-crypto-sha.a","bls12381x.o"))
        for profile,member in profiles:
            archive=(args.build/("linux-"+args.isa)/profile).resolve()
            print(args.isa,profile,"sha256="+hashlib.sha256(archive.read_bytes()).hexdigest(),flush=True)
            subprocess.run(["ar","x",str(archive),member],cwd=temp,check=True)
            if args.isa == "x86_64":
                subprocess.run(["objcopy","--globalize-symbol=crypto_bls_fp_sqrt",member],cwd=temp,check=True)
                command=["cc","-Werror","-O2","-no-pie","test.c",member,str(archive),"-o","test"]; runner=["./test"]
            else:
                globalize_elf_symbol(temp/member,"crypto_bls_fp_sqrt")
                target,march,emulator=(("aarch64-linux-gnu","-march=armv8-a","qemu-aarch64") if args.isa=="arm64" else ("riscv64-linux-gnu","-march=rv64gc","qemu-riscv64"))
                command=["clang","--target="+target,march,"-Werror","-O2","-static","-fuse-ld=lld","test.c",member,str(archive),"-o","test"]; runner=[emulator,"./test"]
            subprocess.run(command,cwd=temp,check=True); subprocess.run(runner,cwd=temp,check=True)
if __name__ == "__main__": main()
