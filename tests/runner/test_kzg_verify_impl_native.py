#!/usr/bin/env python3
"""Exercise both KZG verifier outcomes, signed scalars, infinity and the core ABI."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_core_verify_native import GX, GY, P
from test_bls_g2_uncompress_native import ROOT, R, affine_vectors
from check_bls_fp_neg_standard_vectors import globalize


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 3760, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 3760, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 3952, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 3952, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 4064, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def cases():
    # Multiples of H, G, G followed by z and y. For these public small
    # coefficients the pairing equation is equivalent to integer equality.
    return [
        (0, 0, 0, 0, 0),
        (1, 0, 0, 1, 0),
        (1, 1, 1, 0, 0),
        (1, 1, 0, 0, 0),
        (1, 1, 1, 1, 1),
        (-1, -1, 1, 0, 0),
        (-1, 1, -1, 0, 0),
        (1, -1, 1, 2, 0),
        (1, 0, 1, 2, 1),
        (1, 1, -1, 2, 0),
        (-1, 1, 1, -1, 1),
        (-1, -1, -1, -2, 0),
        (0, 1, 1, -1, 0),
        (1, 0, 0, -1, -1),
        (0, -1, 0, 2, -1),
        (1, 1, 1, 0, 1),
        (1, 1, 1, -1, -1),
        (0, 0, -1, -1, 1),
        (0, 1, -1, 2, -1),
        (1, -1, 0, 1, 1),
        (-1, 1, -1, -2, -1),
        (1, 1, -1, 1, 0),
        (1, 1, 1, 2, 1),
        (0, 0, 1, 1, 1),
    ]


def source(vectors):
    order = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
    _, xy = next(affine_vectors())

    def scalar(k):
        return (k * 2**256 % order).to_bytes(32, "little")

    def point(k, degree):
        x, y = ((GX * R % P,), (GY * R % P,)) if degree == 1 else (xy[:2], xy[2:])
        one = (R,) + (0,) * (degree-1)
        coords = x + tuple(k*t % P for t in y) + one if k else one + one + (0,) * degree
        return b"".join(t.to_bytes(48, "little") for t in coords)

    def array(data):
        return "{" + ",".join(map(str, data)) + "}"

    rows = []
    for s, c, p, z, y in vectors:
        prefix = point(c, 1) + point(p, 1) + scalar(z) + scalar(y)
        rows.append("{%s,%s,%d}" % (array(point(s, 2)), array(prefix), c-y == p*(s-z)))
    return r"""
typedef unsigned long long u64;
typedef unsigned char byte;
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void crypto_kzg_verify_impl(const void *, void *, void *);
extern void abi_call(abi_ctx *);
static const struct vector {byte setup[288], prefix[352]; u64 expected;} vectors[] = {
VECTORS
};
static byte key[320] __attribute__((aligned(16)));
static byte area[5896] __attribute__((aligned(16)));
static u64 result[3];
static abi_ctx ctx;

static int run(void) {
  for (unsigned i=0; i<sizeof(vectors)/sizeof(*vectors); ++i) {
    const struct vector *v = &vectors[i];
    for (unsigned mode=0; mode<2; ++mode) {
      byte paint=mode ? 165 : 90;
      unsigned off=mode ? 8 : 16;
      for (unsigned j=0; j<sizeof(key); ++j)
        key[j]=(j>=off && j<off+288) ? v->setup[j-off] : paint;
      for (unsigned j=0; j<sizeof(area); ++j)
        area[j]=(j>=off && j<off+352) ? v->prefix[j-off] : paint;
      result[0]=result[1]=result[2]=0xa1b2c3d4e5f67890ULL;
      ctx.fn=(u64)crypto_kzg_verify_impl;
      ctx.arg[0]=(u64)(key+off); ctx.arg[1]=(u64)(area+off); ctx.arg[2]=(u64)(result+1);
      ctx.paint=8192;
      abi_call(&ctx);
      if (ctx.fault) return 1;
      if (!ctx.stack || ctx.stack>STACK_BYTES) return 2;
      if (result[1]!=v->expected) return 3;
      if (result[0]!=0xa1b2c3d4e5f67890ULL || result[2]!=result[0]) return 4;
      for (unsigned j=0; j<sizeof(key); ++j)
        if (key[j]!=((j>=off && j<off+288) ? v->setup[j-off] : paint)) return 5;
      for (unsigned j=0; j<sizeof(area); ++j) {
        if ((j<off || j>=off+5864) && area[j]!=paint) return 6;
        if (j>=off && j<off+352 && area[j]!=v->prefix[j-off]) return 7;
      }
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
""".replace("VECTORS", ",\n".join(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    build = parser.parse_args().build
    vectors = list(cases())

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="kzg-verify-impl-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            cfile.write_text(source(vectors).replace("STACK_BYTES", str(stack)))
            member = "bls12381x.o" if profile == "linux-x86_64-sha" else "bls12381.o"
            raw = subprocess.check_output(["llvm-ar", "p", build / platform / archive, member])
            obj = directory / "point.o"
            obj.write_bytes(globalize(raw, b"crypto_kzg_verify_impl"))
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(obj), str(build / platform / archive), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {2 * len(vectors)} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
