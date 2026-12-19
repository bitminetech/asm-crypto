#!/usr/bin/env python3
"""Exercise Ethereum fast aggregate verification, early exits and both signature outcomes on five profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_core_verify_native import cases as single_cases, public_key, GY, P
from test_bls_sign_native import expected
from check_bls_fp_neg_standard_vectors import ROOT


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 4096, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 4096, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 4352, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 4352, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 4496, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def cases():
    infinity = bytes([192]) + bytes(95)
    yield [], 0, infinity, 1
    for i in range(96):
        changed = bytearray(infinity)
        changed[i] ^= 1
        yield [], 0, bytes(changed), 0
    for key, size, signature, ok in single_cases():
        yield [key], size, signature, ok
    key, neg = public_key(GY), public_key(P-GY)
    for size in (0, 55, 513):
        signature = expected(1, size)
        yield [], size, signature, 0
        yield [key, key], size, expected(2, size), 1
        yield [key, key], size, signature, 0
        yield [key, neg], size, signature, 0
        yield [key, neg, key], size, signature, 1
        yield [key, key, neg], size, signature, 1
        yield [bytes(48), key], size, signature, 0
        yield [key, bytes(48)], size, signature, 0


def source(vectors):
    rows = ["{%d, %d, %d, {%s}, {%s}}" %
            (n, ok, len(keys), ", ".join(map(str, b"".join(keys))) or "0", ", ".join(map(str, sig)))
            for keys, n, sig, ok in vectors]
    return r"""
typedef unsigned long long u64;
extern void crypto_bls_eth_fast_aggregate_verify(const void *, const void *, const void *, void *, void *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
static const struct { u64 m, valid, count; byte keys[144], signature[96]; } vectors[] = {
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
          _Alignas(16) byte keys[224], original[224];
          u64 out[3];
          const u64 guard = 0x6f0ceba954c38d12ULL ^ paint;
          const u64 offset = pad ? 48 : 24;
          out[0] = out[2] = guard;
          out[1] = ~guard;
          const u64 start = pad ? 48 : 24;
          for (unsigned i = 0; i < 224; ++i) keys[i] = paint;
          store(keys+8, start + v->count*48);
          store(keys+16, start);
          store(keys+24, v->count);
          for (unsigned i = 0; i < v->count*48; ++i) keys[8+start+i] = v->keys[i];
          for (unsigned i = 0; i < 224; ++i) original[i] = keys[i];
          for (unsigned i = 0; i < 128; ++i)
            signature[i] = i >= 16 && i < 112 ? v->signature[i-16] : paint;
          for (unsigned i = 0; i < sizeof(work); ++i) work[i] = paint;
          prepare(msg, offset, v->m, paint);
          const u64 size = mode == 0 ? 8 : mode == 1 ? 8191 + v->m : mode == 2 ? 8192 + v->m : 8200 + v->m;
          store(work + 16, size);
          abi_ctx ctx;
          ctx.fn = (u64)crypto_bls_eth_fast_aggregate_verify;
          ctx.arg[0] = (u64)(keys+8);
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
          if (out[0] != guard || out[2] != guard) return 4;
          for (unsigned i = 0; i < 224; ++i) if (keys[i] != original[i]) return 5;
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
        with tempfile.TemporaryDirectory(prefix="bls-eth-fast-aggregate-verify-") as temp:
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
