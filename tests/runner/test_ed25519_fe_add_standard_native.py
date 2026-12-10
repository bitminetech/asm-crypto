#!/usr/bin/env python3
"""Exercise the actual Ed25519 field addition entry on Linux."""
import argparse
import hashlib
from pathlib import Path
import random
import subprocess
import sys
import tempfile
sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_ed25519_fe_freeze_standard_native import globalize_elf_symbol

ROOT = Path(__file__).resolve().parents[2]
P = 2**255 - 19
W = 2**256

def limbs(x):
    return ",".join(f"UINT64_C(0x{(x >> (64*i)) & (2**64-1):016x})" for i in range(4))

def vectors():
    rng = random.Random(0xed25519)
    boundary = [0, 1, 37, 38, 39, P-1, P, P+1, 2**255, W-39, W-38, W-1]
    pairs = [(a,b) for a in boundary for b in boundary]
    pairs += [(rng.randrange(W), rng.randrange(W)) for _ in range(512)]
    def result(a,b):
        t = a + b
        t = (t % W) + 38 * (t // W)
        t = (t % W) + 38 * (t // W)
        return t
    cases = [(a, b, result(a, b)) for a, b in pairs]
    assert all(0 <= out < W and out % P == (a + b) % P for a, b, out in cases)
    return cases

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--isa", choices=("x86_64","arm64","riscv64"), default="x86_64")
    args=parser.parse_args()
    rows=",\n".join("{{"+limbs(a)+"},{"+limbs(b)+"},{"+limbs(c)+"}}" for a,b,c in vectors())
    source=r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_ed25519_fe_add(const uint64_t *, const uint64_t *, uint64_t *);
struct test { uint64_t a[4], b[4], expected[4]; };
static const struct test tests[] = { ROWS };
int main(void) {
  for (unsigned i = 0; i < sizeof(tests)/sizeof(tests[0]); ++i) {
    uint64_t a[4], b[4], out[6] = {UINT64_C(0xcafebabedeadbeef),0,0,0,0,UINT64_C(0x0123456789abcdef)};
    memcpy(a, tests[i].a, sizeof(a)); memcpy(b, tests[i].b, sizeof(b));
    uint64_t status = crypto_ed25519_fe_add(a,b,out+1);
    if (status || memcmp(out+1, tests[i].expected, sizeof(a)) ||
        memcmp(a, tests[i].a, sizeof(a)) || memcmp(b, tests[i].b, sizeof(b)) ||
        out[0] != UINT64_C(0xcafebabedeadbeef) || out[5] != UINT64_C(0x0123456789abcdef)) {
      fprintf(stderr, "vector %u failed, status %llu\n", i, (unsigned long long) status); return 1;
    }
  }
  printf("PASS %zu direct addition vectors\n", sizeof(tests)/sizeof(tests[0])); return 0;
}
""".replace("ROWS",rows)
    with tempfile.TemporaryDirectory(prefix="ed25519-add-standard-") as tmp:
        temp=Path(tmp); (temp/"test.c").write_text(source)
        profiles=["libasm-crypto.a"]
        if args.isa in ("x86_64", "arm64"): profiles.append("libasm-crypto-sha.a")
        for profile in profiles:
            archive=(args.build/("linux-"+args.isa)/profile).resolve()
            subprocess.run(["ar","x",str(archive),"ed25519.o"],cwd=temp,check=True)
            obj=temp/"ed25519.o"; before=obj.read_bytes()
            print(args.isa,profile,"archive sha256="+hashlib.sha256(archive.read_bytes()).hexdigest(),flush=True)
            if args.isa == "x86_64":
                subprocess.run(["objcopy","--globalize-symbol=crypto_ed25519_fe_add","ed25519.o"],cwd=temp,check=True)
                command=["cc","-Werror","-O2","-no-pie","test.c","ed25519.o",str(archive),"-o","test"]
                runner=["./test"]
            else:
                globalize_elf_symbol(obj,"crypto_ed25519_fe_add")
                assert len(before)==len(obj.read_bytes())
                target,march,emulator=(("aarch64-linux-gnu","-march=armv8-a","qemu-aarch64") if args.isa=="arm64" else ("riscv64-linux-gnu","-march=rv64gc","qemu-riscv64"))
                command=["clang","--target="+target,march,"-Werror","-O2","-static","-fuse-ld=lld","test.c","ed25519.o",str(archive),"-o","test"]
                runner=[emulator,"./test"]
            subprocess.run(command,cwd=temp,check=True); subprocess.run(runner,cwd=temp,check=True)
if __name__ == "__main__": main()
