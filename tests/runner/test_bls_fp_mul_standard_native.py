#!/usr/bin/env python3
"""Exercise the standard private ABI using the actual Linux archive members."""
import argparse
import random
import struct
import hashlib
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
    full_width = (1 << 384) - 1
    pairs = [(0, 0), (1, 1), (P - 1, P - 1), (P, 1), (P + 1, P - 1),
             (full_width, 1), (full_width, P - 1), (1 << 383, P - 1),
             (1 << 383, 2**384 % P)]
    pairs += [(rng.getrandbits(384), rng.randrange(P)) for _ in range(40)]
    rows = [(a, b, 0) for a, b in pairs]
    rows += [(n, n, 1) for n in (0, 1, P - 1, rng.randrange(P))]
    # b starts eight bytes into a: low five limbs shared, top limb canonical.
    rows.append((full_width, full_width >> 64, 2))
    return rows



def globalize_elf_symbol(path, name):
    """Promote one ELF64 local symbol in a copy, retaining text and relocations."""
    data = bytearray(path.read_bytes())
    if data[:6] != b'\x7fELF\x02\x01':
        raise ValueError('expected little-endian ELF64 object')
    shoff = struct.unpack_from('<Q', data, 40)[0]
    shsize, shcount = struct.unpack_from('<HH', data, 58)
    if shsize != 64:
        raise ValueError('unexpected ELF section header size')
    sections = [struct.unpack_from('<IIQQQQIIQQ', data, shoff + i * shsize) for i in range(shcount)]
    matches = []
    for secidx, sec in enumerate(sections):
        if sec[1] != 2:
            continue
        symoff, symsize, stridx, first_global, entsize = sec[4], sec[5], sec[6], sec[7], sec[9]
        if entsize != 24 or stridx >= len(sections):
            raise ValueError('invalid ELF symbol table')
        strings = sections[stridx]
        strdata = data[strings[4]:strings[4] + strings[5]]
        for index in range(symsize // entsize):
            off = symoff + index * entsize
            nameoff = struct.unpack_from('<I', data, off)[0]
            end = strdata.find(b'\0', nameoff)
            if end >= 0 and strdata[nameoff:end] == name.encode():
                if data[off + 4] != 2 or index >= first_global:
                    raise ValueError('standard symbol is not a local function')
                matches.append((secidx, index, first_global - 1, symoff, entsize))
    if len(matches) != 1:
        raise ValueError('expected one staged local symbol')
    secidx, old, new, symoff, entsize = matches[0]
    before = bytes(data)
    first, last = symoff + old * entsize, symoff + new * entsize
    old_record, last_record = bytes(data[first:first + entsize]), bytes(data[last:last + entsize])
    data[first:first + entsize], data[last:last + entsize] = last_record, old_record
    data[last + 4] = 0x12
    struct.pack_into('<I', data, shoff + secidx * shsize + 44, new)
    for shindex, sec in enumerate(sections):
        kind, off, size, link, ent = sec[1], sec[4], sec[5], sec[6], sec[9]
        if link != secidx:
            continue
        if kind in (4, 9):  # SHT_RELA / SHT_REL
            expected = 24 if kind == 4 else 16
            if ent != expected:
                raise ValueError('unexpected relocation entry size')
            for pos in range(off, off + size, ent):
                info = struct.unpack_from('<Q', data, pos + 8)[0]
                sym = info >> 32
                if sym == old or sym == new:
                    sym = new if sym == old else old
                    struct.pack_into('<Q', data, pos + 8, (sym << 32) | (info & 0xffffffff))
        elif kind in (17, 18):  # group signature or extended symbol indices
            raise ValueError('unsupported symbol table companion')
    for sec in sections:
        if sec[1] == 1 and sec[2] & 4:  # every executable PROGBITS section
            off, size = sec[4], sec[5]
            if data[off:off + size] != before[off:off + size]:
                raise ValueError('symbol promotion altered executable section bytes')
    path.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    parser.add_argument('--isa', choices=('x86_64', 'arm64', 'riscv64'), default='x86_64')
    args = parser.parse_args()
    rows = ',\n'.join('{{' + limbs(a) + '},{' + limbs(b) + '},{' + limbs(a*b*RINV % P) + f'}},{same}}}' for a,b,same in vectors())
    source = r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t crypto_bls_fp_mul_standard(const uint64_t *, const uint64_t *, uint64_t *);
struct test { uint64_t a[6], b[6], expected[6]; int overlap; };
static const struct test tests[] = { ROWS };
int main(void) {
  for (unsigned i = 0; i < sizeof(tests)/sizeof(tests[0]); ++i) {
    uint64_t a[7], b[6];
    memcpy(a, tests[i].a, sizeof(tests[i].a)); memcpy(b, tests[i].b, sizeof(b));
    a[6] = tests[i].overlap == 2 ? b[5] : UINT64_C(0x6767676767676767);
    const uint64_t *right = tests[i].overlap == 2 ? a + 1 : (tests[i].overlap == 1 ? a : b);
    uint64_t saved_a[7];
    memcpy(saved_a, a, sizeof(a));
    for (unsigned fill = 0; fill < 2; ++fill) {
      uint64_t out[8];
      out[0] = UINT64_C(0xcafebabedeadbeef); out[7] = UINT64_C(0x0123456789abcdef);
      memset(out+1, fill ? 0xff : 0x55, sizeof(b));
      uint64_t status = crypto_bls_fp_mul_standard(a, right, out+1);
      if (status != 0 || memcmp(out+1, tests[i].expected, sizeof(b)) ||
          memcmp(a, saved_a, sizeof(a)) || memcmp(b, tests[i].b, sizeof(b)) ||
          out[0] != UINT64_C(0xcafebabedeadbeef) || out[7] != UINT64_C(0x0123456789abcdef)) {
        fprintf(stderr, "vector %u failed, status %llu\n", i, (unsigned long long) status); return 1;
      }
    }
  }
  printf("PASS %zu direct standard-entry vectors\n", sizeof(tests)/sizeof(tests[0]));
  return 0;
}
'''.replace('ROWS', rows)
    with tempfile.TemporaryDirectory(prefix='bls-fp-mul-standard-') as tmp:
        temp = Path(tmp)
        (temp/'test.c').write_text(source)
        profiles = [('libasm-crypto.a', 'bls12381.o')]
        if args.isa == 'x86_64':
            profiles.append(('libasm-crypto-sha.a', 'bls12381x.o'))
        elif args.isa == 'arm64':
            profiles.append(('libasm-crypto-sha.a', 'bls12381.o'))
        for profile, member in profiles:
            archive = (args.build / ('linux-' + args.isa) / profile).resolve()
            digest = hashlib.sha256(archive.read_bytes()).hexdigest()
            subprocess.run(['ar', 'x', str(archive), member], cwd=temp, check=True)
            obj = temp / member
            original = obj.read_bytes()
            print(f'{args.isa} {member} object sha256={hashlib.sha256(original).hexdigest()}', flush=True)
            if args.isa == 'x86_64':
                subprocess.run(['objcopy', '--globalize-symbol=crypto_bls_fp_mul_standard', member], cwd=temp, check=True)
            else:
                globalize_elf_symbol(obj, 'crypto_bls_fp_mul_standard')
                if len(original) != len(obj.read_bytes()):
                    raise ValueError('object size changed during symbol promotion')
            print(f'{args.isa} {profile} archive sha256={digest}', flush=True)
            if args.isa == 'x86_64':
                command = ['cc', '-Werror', '-O2', '-no-pie', 'test.c', member, str(archive), '-o', 'test']
                runner = ['./test']
            else:
                target, march, emulator = (('aarch64-linux-gnu', '-march=armv8-a', 'qemu-aarch64')
                                          if args.isa == 'arm64' else
                                          ('riscv64-linux-gnu', '-march=rv64gc', 'qemu-riscv64'))
                command = ['clang', '--target=' + target, march, '-Werror', '-O2', '-static', '-fuse-ld=lld',
                           'test.c', member, str(archive), '-o', 'test']
                runner = [emulator, './test']
            subprocess.run(command, cwd=temp, check=True)
            subprocess.run(runner, cwd=temp, check=True)


if __name__ == '__main__':
    main()
