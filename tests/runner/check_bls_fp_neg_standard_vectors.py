#!/usr/bin/env python3
"""Exercise the canonical private ABI and affected exact-alias callers directly using isolated, relinked ELF objects.

Run in the pinned build image after platform/build-all.sh. Only a temporary copy
of each object has the two private symbols globalized; production objects are intact.
"""
import os
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)


def globalize(data, symbol):
    """Add a global ELF symbol alias, leaving code and relocations intact."""
    b = bytearray(data)
    assert b[:6] == b"\x7fELF\x02\x01"
    shoff = struct.unpack_from("<Q", b, 40)[0]
    entsize, count = struct.unpack_from("<HH", b, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", b, shoff + i * entsize) for i in range(count)]
    found = 0
    for section_index, sec in enumerate(sections):
        if sec[1] != 2:
            continue
        strings = sections[sec[6]]
        strtab = b[strings[4]:strings[4] + strings[5]]
        for off in range(sec[4], sec[4] + sec[5], sec[9]):
            name = struct.unpack_from("<I", b, off)[0]
            end = strtab.find(b"\0", name)
            if strtab[name:end] == symbol:
                assert b[off + 4] == 2  # local function
                # Append a global alias without changing any existing symbol index.
                alias = bytearray(b[off:off + sec[9]])
                alias[4] = 0x12
                symtab = bytes(b[sec[4]:sec[4] + sec[5]])
                b.extend(b"\0" * (-len(b) % 8))
                new_offset = len(b)
                b.extend(symtab + alias)
                header = shoff + section_index * entsize
                struct.pack_into("<Q", b, header + 24, new_offset)
                struct.pack_into("<Q", b, header + 32, sec[5] + sec[9])
                found += 1
    assert found == 1
    return b


def limbs(n):
    return ", ".join("0x%016xULL" % ((n >> (64 * i)) & ((1 << 64) - 1)) for i in range(6))


def main():
    values = [0, 1, 2, P - 1, P - 2, int("123456789abcdef" * 6, 16) % P]
    rows = ",\n".join("{{%s}, {%s}}" % (limbs(a), limbs((-a) % P)) for a in values)
    source = r"""
typedef unsigned long long u64;
extern u64 crypto_bls_fp_neg(const u64 *, u64 *);
extern u64 crypto_bls_g1_neg(const u64 *, u64 *);
extern void crypto_bls_fp2_neg_legacy(u64 *, const u64 *);
/* These callers never reach this unrelated dependency of the full object. */
void crypto_sha256(void) { __builtin_trap(); }
struct vector { u64 a[6], expected[6]; };
static const struct vector vectors[] = {
ROWS
};
static int run(void) {
  for (unsigned k = 0; k < sizeof(vectors)/sizeof(vectors[0]); ++k) {
    u64 a[6], out[8];
    for (unsigned i = 0; i < 6; ++i) { a[i] = vectors[k].a[i]; }
    for (unsigned i = 0; i < 8; ++i) out[i] = 0xdeadbeef12345678ULL;
    u64 status = crypto_bls_fp_neg(a, out + 1);
    if (status != 0 || out[0] != 0xdeadbeef12345678ULL || out[7] != 0xdeadbeef12345678ULL) return 1 + k;
    for (unsigned i = 0; i < 6; ++i)
      if (out[i+1] != vectors[k].expected[i] || a[i] != vectors[k].a[i]) return 16 + k;
  }
  /* Both higher-level callers document exact alias support. Check it against
     a separate call and against independently computed field vectors. */
  for (unsigned k = 0; k < sizeof(vectors)/sizeof(vectors[0]); ++k) {
    u64 point[18], separate[18], in_place[18], fp2[12], fp2_separate[12], fp2_alias[12];
    for (unsigned i = 0; i < 6; ++i) {
      point[i] = vectors[(k + 1) % 6].a[i];
      point[i+6] = vectors[k].a[i];
      point[i+12] = vectors[(k + 2) % 6].a[i];
      fp2[i] = vectors[k].a[i]; fp2[i+6] = vectors[(k + 1) % 6].a[i];
    }
    for (unsigned i = 0; i < 18; ++i) in_place[i] = point[i];
    for (unsigned i = 0; i < 12; ++i) fp2_alias[i] = fp2[i];
    if (crypto_bls_g1_neg(point, separate) || crypto_bls_g1_neg(in_place, in_place)) return 32 + k;
    crypto_bls_fp2_neg_legacy(fp2_separate, fp2); crypto_bls_fp2_neg_legacy(fp2_alias, fp2_alias);
    for (unsigned i = 0; i < 18; ++i) {
      u64 want = i < 6 || i >= 12 ? point[i] : vectors[k].expected[i - 6];
      if (separate[i] != want || in_place[i] != want) return 48 + k;
    }
    for (unsigned i = 0; i < 12; ++i) {
      u64 want = i < 6 ? vectors[k].expected[i] : vectors[(k + 1) % 6].expected[i-6];
      if (fp2_separate[i] != want || fp2_alias[i] != want) return 64 + k;
    }
  }
  return 0;
}
#if defined(__x86_64__)
__attribute__((force_align_arg_pointer))
#endif
void _start(void) {
  long result = run();
#if defined(__x86_64__)
  __asm__ volatile("syscall" : : "a"(60L), "D"(result) : "rcx", "r11", "memory");
#elif defined(__aarch64__)
  register long x0 __asm__("x0") = result; register long x8 __asm__("x8") = 93;
  __asm__ volatile("svc 0" : : "r"(x0), "r"(x8) : "memory");
#elif defined(__riscv)
  register long a0 __asm__("a0") = result; register long a7 __asm__("a7") = 93;
  __asm__ volatile("ecall" : : "r"(a0), "r"(a7) : "memory");
#endif
  __builtin_unreachable();
}
""".replace("ROWS", rows)
    targets = [("linux-x86_64", "x86_64-linux-gnu", []),
               ("linux-arm64", "aarch64-linux-gnu", ["qemu-aarch64"]),
               ("linux-riscv64", "riscv64-linux-gnu", ["qemu-riscv64"])]
    with tempfile.TemporaryDirectory(prefix="bls-fp-neg-vectors-") as td:
        td = Path(td)
        cfile = td / "vectors.c"
        cfile.write_text(source)
        for platform, triple, runner in targets:
            obj = td / "bls12381.o"
            raw = (ROOT / "build" / platform / "bls12381.o").read_bytes()
            obj.write_bytes(globalize(globalize(raw, b"crypto_bls_fp_neg"), b"crypto_bls_fp2_neg_legacy"))
            exe = td / "vectors"
            subprocess.run(["clang", "--target=" + triple, "-fuse-ld=lld", "-O2", "-Werror", "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start", str(cfile), str(obj), "-o", str(exe)], check=True)
            subprocess.run(runner + [str(exe)], check=True)
            print(platform + ": canonical leaf and exact-alias callers passed %d vectors" % len(values), flush=True)


if __name__ == "__main__":
    main()
