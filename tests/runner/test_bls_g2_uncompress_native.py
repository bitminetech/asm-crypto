#!/usr/bin/env python3
"""Check G2 uncompression and decoding on the five Linux build profiles."""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT, globalize, limbs

sys.path.insert(0, str(ROOT / "tests" / "generator"))
from bls_g2_affine_vectors import P, R, inverse, mul, montgomery, vectors as affine_vectors
from bls_g2_compress_vectors import compress

TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", (1792, 3280), "x86_64-linux-gnu", "bls12381.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", (1792, 3280), "x86_64-linux-gnu", "bls12381x.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", (1856, 3472), "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", (1856, 3472), "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", (1968, 3536), "riscv64-linux-gnu", "bls12381.o", ["qemu-riscv64"]),
)


def vectors():
    # Each row gives the encoded input and both expected ABI results.
    infinity = (R, 0, R, 0, 0, 0)
    yield bytes([0xc0]) + bytes(95), infinity, infinity
    for head in range(256):
        if head & 0xc0 == 0x80 or head == 0xc0:
            continue
        yield bytes([head]) + bytes(95), None, None
    for index in range(1, 96):
        for value in (1, 0x80, 0xff):
            buf = bytearray(96)
            buf[0], buf[index] = 0xc0, value
            yield bytes(buf), None, None
    for high, low in ((P, 0), (0, P), (P, P), (2**381 - 1, 2**384 - 1)):
        data = bytearray(high.to_bytes(48, "big") + low.to_bytes(48, "big"))
        data[0] |= 0x80
        yield bytes(data), None, None
    point, xy = next(affine_vectors())
    for sign in (1, -1):
        affine = xy[:2] + tuple(sign * y % P for y in xy[2:])
        jacobian = affine + (R, 0)
        yield bytes(compress(point, affine)), jacobian, jacobian

    # For x = 0, the norm of x^3 + (4,4) is a quadratic non-residue.
    assert pow(32, (P - 1) // 2, P) == P - 1
    yield bytes([0x80]) + bytes(95), None, None
    yield bytes([0xa0]) + bytes(95), None, None
    # Construct a finite point outside the subgroup. Confirm this independently
    # with affine multiplication by the subgroup order.
    x = (2, 0)
    for norm in (pow(160, (P + 1) // 4, P), -pow(160, (P + 1) // 4, P)):
        y0 = pow((12 + norm) * pow(2, -1, P) % P, (P + 1) // 4, P)
        y = (y0, 2 * pow(y0, -1, P) % P)
        if mul(y, y) == (12, 4):
            break
    assert mul(y, y) == (12, 4)
    assert multiply_order((x, y)) is not None
    for sign in (1, -1):
        affine = montgomery(x) + montgomery(tuple(sign * c % P for c in y))
        jacobian = affine + (R, 0)
        yield bytes(compress(jacobian, affine)), jacobian, None


def multiply_order(point):
    def sub(a, b):
        return tuple((x - y) % P for x, y in zip(a, b))

    def add(p, q):
        if p is None or q is None:
            return p or q
        x, y = p
        u, v = q
        if x == u:
            if y != v or y == (0, 0):
                return None
            slope = mul(mul((3, 0), mul(x, x)), inverse(mul((2, 0), y)))
        else:
            slope = mul(sub(v, y), inverse(sub(u, x)))
        a = sub(sub(mul(slope, slope), x), u)
        return a, sub(mul(slope, sub(x, a)), y)

    result = None
    order = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
    for bit in bin(order)[2:]:
        result = add(result, result)
        if bit == "1":
            result = add(result, point)
    return result


def source(cases, decode):
    rows = []
    for case in cases:
        want = case[2 if decode else 1]
        rows.append("{ {%s}, {%s}, %d }" % (", ".join(map(str, case[0])),
                    ", ".join(map(limbs, want)) if want else "0", 0 if want else 10))
    return r"""
typedef unsigned long long u64;
extern u64 ENTRY(const unsigned char *, u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

void crypto_sha256(void) { __builtin_trap(); }
static const struct { unsigned char bytes[96]; u64 want[36]; u64 status; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 input[14], output[38];
    unsigned char *bytes = (unsigned char *)(input + 1);
    u64 *out = output + 1;
    input[0] = input[13] = guard;
    output[0] = output[37] = guard;
    for (unsigned i = 0; i < 96; ++i) bytes[i] = vectors[row].bytes[i];
    for (unsigned pass = 0; pass < 2; ++pass) {
      for (unsigned i = 0; i < 36; ++i) out[i] = (guard ^ i) + pass;
      abi_ctx ctx;
      ctx.fn = (u64)ENTRY;
      ctx.arg[0] = (u64)bytes;
      ctx.arg[1] = (u64)out;
      ctx.arg[2] = ctx.arg[3] = ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
      ctx.paint = 4096;
      abi_call(&ctx);
      if (ctx.status != vectors[row].status) return 1;
      if (ctx.fault != 0) return 5;
      if (ctx.stack > STACK_BYTES) return 6;
      for (unsigned i = 0; i < 96; ++i) {
        if (bytes[i] != vectors[row].bytes[i]) return 2;
      }
      for (unsigned i = 0; i < 36; ++i) {
        if (out[i] != (ctx.status ? (guard ^ i) + pass : vectors[row].want[i])) return 3;
      }
      if (input[0] != guard || input[13] != guard || output[0] != guard || output[37] != guard) return 4;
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
  register long x0 __asm__("x0") = result;
  register long x8 __asm__("x8") = 93;
  __asm__ volatile("svc 0" : : "r"(x0), "r"(x8) : "memory");
#elif defined(__riscv)
  register long a0 __asm__("a0") = result;
  register long a7 __asm__("a7") = 93;
  __asm__ volatile("ecall" : : "r"(a0), "r"(a7) : "memory");
#endif
  __builtin_unreachable();
}
""".replace("ROWS", ",\n".join(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--isa", choices=("x86_64", "arm64", "riscv64"))
    parser.add_argument("--decode", action="store_true")
    args = parser.parse_args()
    entry = "crypto_bls_g2_decode" if args.decode else "crypto_bls_g2_uncompress"
    build = args.build
    cases = list(vectors())
    with tempfile.TemporaryDirectory(prefix="bls-g2-parse-vectors-") as temp:
        directory = Path(temp)
        cfile = directory / "vectors.c"
        for profile, isa, march, stack, triple, member, runner in TARGETS:
            if args.isa is not None and args.isa != isa:
                continue
            cfile.write_text(source(cases, args.decode).replace("ENTRY", entry).replace("STACK_BYTES", str(stack[args.decode])))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", build / platform / archive, member])
            obj = directory / "vectors.o"
            obj.write_bytes(raw if args.decode else globalize(raw, entry.encode()))
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            print(f"{profile}: {2 * len(cases)} direct ABI vectors passed", flush=True)


if __name__ == "__main__":
    main()
