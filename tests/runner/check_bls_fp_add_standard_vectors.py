#!/usr/bin/env python3
"""Exercise the staged private ABI directly using isolated, relinked ELF objects.

Run in the pinned build image after platform/build-all.sh. Only a temporary copy
of each object has the private symbol globalized; production objects are intact.
"""
import os
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)
SYMBOL = b"crypto_bls_fp_add_standard"


def globalize(data):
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
            if strtab[name:end] == SYMBOL:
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
    pairs = [(0, 0, 0), (0, 1, 0), (1, 1, 1), (P - 1, 1, 0),
             (P - 1, P - 1, 1), (P - 2, P - 1, 0),
             (int("123456789abcdef" * 6, 16) % P, int("fedcba987654321" * 6, 16) % P, 0)]
    rows = ",\n".join("{{%s}, {%s}, {%s}, %d}" %
                       (limbs(a), limbs(b), limbs((a + b) % P), same)
                       for a, b, same in pairs)
    source = r"""
typedef unsigned long long u64;
extern u64 crypto_bls_fp_add_standard(const u64 *, const u64 *, u64 *);
/* The tested leaf never reaches this unrelated dependency of the full object. */
void crypto_sha256(void) { __builtin_trap(); }
struct vector { u64 a[6], b[6], expected[6]; int same; };
static const struct vector vectors[] = {
ROWS
};
static int run(void) {
  for (unsigned k = 0; k < sizeof(vectors)/sizeof(vectors[0]); ++k) {
    u64 a[6], b[6], out[8];
    for (unsigned i = 0; i < 6; ++i) { a[i] = vectors[k].a[i]; b[i] = vectors[k].b[i]; }
    for (unsigned i = 0; i < 8; ++i) out[i] = 0xdeadbeef12345678ULL;
    u64 status = crypto_bls_fp_add_standard(a, vectors[k].same ? a : b, out + 1);
    if (status != 0 || out[0] != 0xdeadbeef12345678ULL || out[7] != 0xdeadbeef12345678ULL) return 1 + k;
    for (unsigned i = 0; i < 6; ++i)
      if (out[i+1] != vectors[k].expected[i] || a[i] != vectors[k].a[i] || b[i] != vectors[k].b[i]) return 16 + k;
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
    with tempfile.TemporaryDirectory(prefix="bls-fp-add-vectors-") as td:
        td = Path(td)
        cfile = td / "vectors.c"
        cfile.write_text(source)
        for platform, triple, runner in targets:
            obj = td / "bls12381.o"
            obj.write_bytes(globalize((ROOT / "build" / platform / "bls12381.o").read_bytes()))
            exe = td / "vectors"
            subprocess.run(["clang", "--target=" + triple, "-fuse-ld=lld", "-O2", "-Werror", "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start", str(cfile), str(obj), "-o", str(exe)], check=True)
            subprocess.run(runner + [str(exe)], check=True)
            print(platform + ": staged entry passed %d direct ABI vectors" % len(pairs), flush=True)


if __name__ == "__main__":
    main()
