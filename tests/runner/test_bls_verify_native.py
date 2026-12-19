#!/usr/bin/env python3
"""Exercise verification, early exits and both signature outcomes on five profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_sign_native import ORDER, expected
from check_bls_fp_neg_standard_vectors import ROOT, limbs
from bls_g2_affine_vectors import P, affine
from bls_g2_compress_vectors import compress
from bls_g2_in_subgroup_vectors import vectors as subgroups
from bls_pairing_check_vectors import GX, GY


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 3840, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 3840, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 4064, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 4064, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 4192, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def public_key(y):
    return (GX | (4 + int(2 * y > P)) << 381).to_bytes(48, "big")


def cases():
    for i, size in enumerate((0, 1, 55, 56, 63, 64, 129, 513)):
        key = public_key(GY)
        negative = public_key(P - GY)
        signature = expected(1, size)
        yield key, size, signature, 1
        yield negative, size, signature, 0
        if i == 1:
            yield negative, size, expected(ORDER - 1, size), 1
            yield key, size + 1, signature, 0
    key = public_key(GY)
    outside, member = list(subgroups())[-1]
    if member:
        raise ValueError("missing negative subgroup case")
    yield key, 1, compress(outside, affine(outside[:2], outside[2:4], outside[4:])), 0
    for malformed in (bytes(96), bytes([255]) * 96, b"\xe0" + bytes(95), b"\xc0" + bytes(94) + b"\x01"):
        yield key, 0, malformed, 0
    yield key, 55, b"\xc0" + bytes(95), 0

    valid = expected(1, 55)
    for malformed in (bytes(48), bytes([255])*48, b"\xc0"+bytes(47), b"\xe0"+bytes(47),
                      b"\x80"+bytes(47), (2**383 + P).to_bytes(48, "big")):
        yield malformed, 55, valid, 0


def source(vectors):
    rows = ["{%d, %d, {%s}, {%s}}" % (n, ok, limbs(int.from_bytes(key, "little")), ", ".join(map(str, sig)))
            for key, n, sig, ok in vectors]
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_verify(const void *, const void *, const void *, void *, void *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
static const struct { u64 m, valid, key[6]; byte signature[96]; } vectors[] = {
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
        for (unsigned mode = 0; mode < 4; ++mode) {
          const byte paint = fill ? 0x5a : 0xa5;
          _Alignas(16) byte msg[640], copy[640], work[9216], signature[128];
          u64 key[8], out[3];
          const u64 guard = 0x6f0ceba954c38d12ULL ^ paint;
          const u64 offset = pad ? 48 : 24;
          key[0] = key[7] = out[0] = out[2] = guard;
          out[1] = ~guard;
          for (unsigned i = 0; i < 6; ++i) key[i+1] = v->key[i];
          for (unsigned i = 0; i < 128; ++i)
            signature[i] = i >= 16 && i < 112 ? v->signature[i-16] : paint;
          for (unsigned i = 0; i < sizeof(work); ++i) work[i] = paint;
          prepare(msg, offset, v->m, paint);
          const u64 size = mode == 0 ? 8 : mode == 1 ? 8191 + v->m : mode == 2 ? 8192 + v->m : 8200 + v->m;
          store(work + 16, size);
          abi_ctx ctx;
          ctx.fn = (u64)crypto_bls_verify;
          ctx.arg[0] = (u64)(key+1);
          ctx.arg[1] = (u64)msg;
          ctx.arg[2] = (u64)(signature+16);
          ctx.arg[3] = (u64)(work+16);
          ctx.arg[4] = (u64)(out+1);
          ctx.more[0] = ctx.more[1] = 0;
          ctx.paint = 8192;
          abi_call(&ctx);
          if (ctx.fault != 0) return 1;
          if (!ctx.stack || ctx.stack > STACK_BYTES) return 2;
          if (ctx.status != (mode < 2)) return 9;
          if (out[1] != (mode < 2 ? ~guard : v->valid)) return 3;
          if (key[0] != guard || key[7] != guard || out[0] != guard || out[2] != guard) return 4;
          for (unsigned i = 0; i < 6; ++i) if (key[i+1] != v->key[i]) return 5;
          prepare(copy, offset, v->m, paint);
          for (unsigned i = 0; i < 640; ++i) if (msg[i] != copy[i]) return 6;
          for (unsigned i = 0; i < 128; ++i)
            if (signature[i] != (i >= 16 && i < 112 ? v->signature[i-16] : paint)) return 7;
          for (unsigned i = 0; i < sizeof(work); ++i)
            if (i >= 16 && i < 24) {
              if (work[i] != (byte)(size >> (8 * (i - 16)))) return 10;
            } else if ((mode < 2 || i < 16 || i >= 16 + size) && work[i] != paint) return 8;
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
        with tempfile.TemporaryDirectory(prefix="bls-verify-") as temp:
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
