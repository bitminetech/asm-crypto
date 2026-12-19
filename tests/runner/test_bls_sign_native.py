#!/usr/bin/env python3
"""Run the BLS signing entry against independent integer vectors."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hashlib import sha256
from test_bls_hash_to_g2_point_native import isogeny, sum_points, clear
from check_bls_fp_neg_standard_vectors import ROOT
from bls_g2_affine_vectors import P, affine
from bls_g2_mul_vectors import multiply
from bls_g2_compress_vectors import compress


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 2912, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 2912, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 3136, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 3136, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 3232, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


ORDER = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
TAG = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_"


def expected(key, size):
    message = bytes((37 * j + 11) % 256 for j in range(size))
    suffix = TAG + bytes([len(TAG)])
    seed = sha256(bytes(64) + message + bytes([1, 0, 0]) + suffix).digest()
    block = bytes(32)
    data = bytearray()
    for index in range(1, 9):
        block = sha256(bytes(a ^ b for a, b in zip(seed, block)) + bytes([index]) + suffix).digest()
        data.extend(block)
    fields = [int.from_bytes(data[i:i + 64], "big") % P for i in range(0, 256, 64)]
    point = clear(sum_points(isogeny(fields[:2]), isogeny(fields[2:])))
    product = multiply(point, key)
    return compress(product, affine(product[:2], product[2:4], product[4:]))


def cases():
    for key, size in [(0, 0), (ORDER, 63), (ORDER+1, 56), (2**256-1, 1),
                      (1, 0), (2, 1), (3, 55), (ORDER-1, 56), (2**64, 63), (2**128+1, 64),
                      (2**192+1, 129), (int("5a"*32, 16), 513)]:
        bad = key == 0 or key >= ORDER
        yield key.to_bytes(32, "big"), size, int(bad), bytes(96) if bad else expected(key, size)


def source(vectors):
    rows = ["{ %d, %d, { %s }, { %s } }" % (m, bad, ", ".join(map(str, key)), ", ".join(map(str, want)))
            for key, m, bad, want in vectors]
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_sign(const void *, const void *, void *, void *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
static const struct { u64 m, bad; byte key[32], want[96]; } vectors[] = {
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
        _Alignas(16) byte msg[640], key[64], copy[640], work[9216], out[320];
        const u64 offset = pad ? 47 : 24;
        const u64 required = 8192 + v->m;
        const u64 sizes[] = {8, required - 1, required, required + 29};
        for (unsigned trial = 0; trial < 4; ++trial) {
          const u64 size = sizes[trial];
          const int short_buffer = size < required;
          prepare(msg, offset, v->m, paint);
          for (unsigned i = 0; i < 64; ++i) key[i] = i >= 16 && i < 48 ? v->key[i-16] : paint;
          for (unsigned i = 0; i < sizeof(work); ++i) work[i] = paint;
          for (unsigned i = 0; i < sizeof(out); ++i) out[i] = paint;
          store(work+16, size);
          abi_ctx ctx;
          ctx.fn = (u64)crypto_bls_sign;
          ctx.arg[0] = (u64)(key+16);
          ctx.arg[1] = (u64)msg;
          ctx.arg[2] = (u64)(work+16);
          ctx.arg[3] = (u64)(out+16);
          ctx.arg[4] = 0;
          ctx.more[0] = ctx.more[1] = 0;
          ctx.paint = 4096;
          abi_call(&ctx);
          const u64 code = v->bad ? 4 : (u64)short_buffer;
          if (ctx.status != code) return 1;
          if (ctx.fault != 0) return 5;
          if (!ctx.stack || ctx.stack > STACK_BYTES) return 6;
          prepare(copy, offset, v->m, paint);
          for (unsigned i = 0; i < 640; ++i) if (msg[i] != copy[i]) return 2;
          for (unsigned i = 0; i < 64; ++i)
            if (key[i] != (i >= 16 && i < 48 ? v->key[i-16] : paint)) return 7;
          for (unsigned i = 0; i < sizeof(work); ++i) {
            if (i >= 16 && i < 24) {
              if (work[i] != (byte)(size >> (8 * (i-16)))) return 8;
            } else if ((code || i < 16 || i >= 16 + size) && work[i] != paint) return 4;
          }
          for (unsigned i = 0; i < sizeof(out); ++i) {
            if (!code && i >= 16 && i < 112) {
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
        with tempfile.TemporaryDirectory(prefix="bls-sign-vectors-") as temp:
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
