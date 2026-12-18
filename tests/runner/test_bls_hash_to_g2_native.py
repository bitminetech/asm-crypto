#!/usr/bin/env python3
"""Run the public hash-to-G2 entry against independent integer vectors."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_hash_to_g2_point_native import cases
from check_bls_fp_neg_standard_vectors import ROOT
from bls_g2_affine_vectors import affine, ordinary


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 3072, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 3072, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 3296, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 3296, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 3392, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def expected(point):
    coords = affine(point[:2], point[2:4], point[4:])
    return b"".join(n.to_bytes(48, "big") for n in ordinary(coords))


def source(vectors):
    rows = ["{ %d, %d, { %s } }" % (m, d, ", ".join(map(str, expected(point)))) for m, d, point in vectors]
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_hash_to_g2(const void *, const void *, void *, void *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
static const struct { u64 m, d; byte want[192]; } vectors[] = {
ROWS
};

static void store(byte *dst, u64 value) {
  for (unsigned j = 0; j < 8; ++j) dst[j] = value >> (8 * j);
}

static void prepare(byte *p, u64 offset, u64 count, byte fill) {
  for (unsigned j = 0; j < 640; ++j) p[j] = fill;
  store(p, count + offset);
  store(p + 8, offset);
  store(p + 16, count);
  for (unsigned j = 0; j < count; ++j) p[offset+j] = 37*j + 11;
}

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    const typeof(vectors[0]) *v = &vectors[row];
    for (unsigned pad = 0; pad < 2; ++pad) {
      for (unsigned fill = 0; fill < 2; ++fill) {
        const byte paint = fill ? 0x5a : 0xa5;
        _Alignas(16) byte msg[640], dst[640], copy[640], work[6144], out[320];
        const u64 offset = pad ? 47 : 24;
        const u64 required = 4096 + v->m + v->d;
        const u64 sizes[] = {8, required - 1, required, required + 29};
        for (unsigned trial = 0; trial < 4; ++trial) {
          const u64 size = sizes[trial];
          const int short_buffer = size < required;
          prepare(msg, offset, v->m, paint);
          prepare(dst, offset, v->d, paint);
          for (unsigned i = 0; i < sizeof(work); ++i) work[i] = paint;
          for (unsigned i = 0; i < sizeof(out); ++i) out[i] = paint;
          store(work+16, size);
          abi_ctx ctx;
          ctx.fn = (u64)crypto_bls_hash_to_g2;
          ctx.arg[0] = (u64)msg;
          ctx.arg[1] = (u64)dst;
          ctx.arg[2] = (u64)(work+16);
          ctx.arg[3] = (u64)(out+16);
          ctx.arg[4] = 0;
          ctx.more[0] = ctx.more[1] = 0;
          ctx.paint = 4096;
          abi_call(&ctx);
          if (ctx.status != (u64)short_buffer) return 1;
          if (ctx.fault != 0) return 5;
          if (!ctx.stack || ctx.stack > STACK_BYTES) return 6;
          prepare(copy, offset, v->m, paint);
          for (unsigned i = 0; i < 640; ++i) if (msg[i] != copy[i]) return 2;
          prepare(copy, offset, v->d, paint);
          for (unsigned i = 0; i < 640; ++i) if (dst[i] != copy[i]) return 7;
          for (unsigned i = 0; i < sizeof(work); ++i) {
            if (i >= 16 && i < 24) {
              if (work[i] != (byte)(size >> (8 * (i-16)))) return 8;
            } else if ((short_buffer || i < 16 || i >= 16 + size) && work[i] != paint) return 4;
          }
          for (unsigned i = 0; i < sizeof(out); ++i) {
            if (!short_buffer && i >= 16 && i < 208) {
              if (out[i] != v->want[i-16]) return 3;
            } else if (out[i] != paint) return 9;
          }
        }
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
""".replace("ROWS", ",\n".join(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    build = parser.parse_args().build
    vectors = list(cases())

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="bls-hash-g2-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            cfile.write_text(source(vectors).replace("STACK_BYTES", str(stack)))
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(build / platform / archive), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {16 * len(vectors)} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
