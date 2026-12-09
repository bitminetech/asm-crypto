#!/usr/bin/env python3
"""Exercise the staged private ABI using the actual Linux x86 archive members."""
import argparse
import random
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
P = int('1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab', 16)
RINV = pow(2**384, -1, P)


def limbs(x):
    return ','.join(f'UINT64_C(0x{(x >> (64 * i)) & (2**64 - 1):016x})' for i in range(6))


def vectors():
    rng = random.Random(0xb15f00d)
    pairs = [(0, 0), (1, 1), (P-1, P-1), (P, 1), (P+1, P-1), (2**384-1, 1), (2**384-1, P-1)]
    pairs += [(rng.getrandbits(384), rng.randrange(P)) for _ in range(40)]
    pairs += [(n, n) for n in (0, 1, P-1, rng.randrange(P))]
    return [(a, b, int(a == b and index >= len(pairs)-4)) for index, (a, b) in enumerate(pairs)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    args = parser.parse_args()
    rows = ',\n'.join('{{' + limbs(a) + '},{' + limbs(b) + '},{' + limbs(a*b*RINV % P) + f'}},{same}}}' for a,b,same in vectors())
    source = r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_bls_fp_mul_standard(const uint64_t *, const uint64_t *, uint64_t *);
struct test { uint64_t a[6], b[6], expected[6]; int same; };
static const struct test tests[] = { ROWS };
int main(void) {
  for (unsigned i = 0; i < sizeof(tests)/sizeof(tests[0]); ++i) {
    uint64_t a[6], b[6], out[8] = {UINT64_C(0xcafebabedeadbeef),0,0,0,0,0,0,UINT64_C(0x0123456789abcdef)};
    memcpy(a, tests[i].a, sizeof(a)); memcpy(b, tests[i].b, sizeof(b));
    uint64_t status = crypto_bls_fp_mul_standard(a, tests[i].same ? a : b, out+1);
    if (status != 0 || memcmp(out+1, tests[i].expected, sizeof(a)) ||
        memcmp(a, tests[i].a, sizeof(a)) || memcmp(b, tests[i].b, sizeof(b)) ||
        out[0] != UINT64_C(0xcafebabedeadbeef) || out[7] != UINT64_C(0x0123456789abcdef)) {
      fprintf(stderr, "vector %u failed, status %llu\n", i, (unsigned long long) status); return 1;
    }
  }
  printf("PASS %zu direct staged-entry vectors\n", sizeof(tests)/sizeof(tests[0]));
  return 0;
}
'''.replace('ROWS', rows)
    with tempfile.TemporaryDirectory(prefix='bls-fp-mul-standard-') as tmp:
        temp = Path(tmp)
        (temp/'test.c').write_text(source)
        for profile, member in (('libasm-crypto.a', 'bls12381.o'),
                                ('libasm-crypto-sha.a', 'bls12381x.o')):
            archive = (args.build/'linux-x86_64'/profile).resolve()
            subprocess.run(['ar', 'x', str(archive), member], cwd=temp, check=True)
            subprocess.run(['objcopy', '--globalize-symbol=crypto_bls_fp_mul_standard', member], cwd=temp, check=True)
            subprocess.run(['cc', '-Werror', '-O2', '-no-pie', 'test.c', member, str(archive), '-o', 'test'], cwd=temp, check=True)
            print(profile, flush=True)
            subprocess.run([str(temp/'test')], check=True)


if __name__ == '__main__':
    main()
