#!/usr/bin/env python3
"""Check indexed BLS verification, exact cache writes, ABI preservation and stack bounds."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_core_verify_native import public_key, GX, GY, P
from test_bls_fast_aggregate_verify_native import cases as aggregate_cases
from test_bls_sign_native import expected
from check_bls_fp_neg_standard_vectors import ROOT


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 4160, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 4160, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 4352, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 4352, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 4480, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def cases():
    for keys, size, signature, valid in aggregate_cases():
        indices = [keys.index(k) for k in keys]
        yield keys, indices, size, signature, valid
    key = public_key(GY)
    neg = public_key(P - GY)
    for indices in ([3], [0, 3], [1, 2**64 - 1, 0], [2, 1], [1, 2, 0]):
        yield [key, neg, bytes(48)], indices, 1, expected(1, 1), 0
    yield [key, neg, key], [2, 0, 1], 55, expected(1, 55), 1
    yield [neg, key, key], [2, 2, 0], 55, expected(1, 55), 1


def source(vectors):
    def cbytes(value):
        return "{" + ", ".join(map(str, value)) + "}"

    def entry(key):
        y = {public_key(GY): GY, public_key(P - GY): P - GY}.get(key)
        point = b"".join(((v << 384) % P).to_bytes(48, "little") for v in (GX, y)) if y else bytes(96)
        return (1 if y else 2).to_bytes(8, "little") + key + point

    rows = []
    for keys, indices, n, sig, valid in vectors:
        table = keys + [bytes(48)] * (3 - len(keys))
        seq = ", ".join(f"{i}ULL" for i in indices) or "0"
        rows.append("{%d, %d, %d, {%s}, {%s}, %s}" %
                    (n, valid, len(indices), seq, ", ".join(cbytes(entry(k)) for k in table), cbytes(sig)))
    return r"""
typedef unsigned long long u64;
extern void crypto_bls_fast_aggregate_verify_cached(const void *, const void *, void *, const void *,
                                                   const void *, void *, void *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
static const struct { u64 m, valid, count, indices[3]; byte entries[3][152], signature[96]; } vectors[] = {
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
  for (unsigned pad = 0; pad < 2; ++pad) {
    const u64 offset = pad ? 48 : 24;
    const u64 base = pad ? 56 : 32, stride = pad ? 128 : 48;
    _Alignas(16) byte cache[544], want[544];
    for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
      const typeof(vectors[0]) *v = &vectors[row];
      const byte paint = pad ? 0x5a : 0xa5;
      // In the padded layout reuse the previous call's cache, including stale keys.
      if (!pad || !row) {
        for (unsigned j = 0; j < 544; ++j) cache[j] = paint;
        store(cache+16, base + 3*152);
        store(cache+24, stride);
        store(cache+32, base);
        store(cache+40, 3);
        for (unsigned j = 0; j < 3; ++j) store(cache+16+base+152*j, 0);
        for (unsigned j = 0; j < 544; ++j) want[j] = cache[j];
      }
      for (unsigned mode = 0; mode < 4; ++mode) {
        const u64 size = mode == 0 ? 8 : mode == 1 ? 8191 + v->m : mode == 2 ? 8192 + v->m : 8200 + v->m;
        _Alignas(16) byte msg[640], copy[640], work[9216], signature[128];
        _Alignas(16) byte keys[336], original[336], indices[96], before[96];
        const u64 guard = 0x6f0ceba954c38d12ULL ^ paint;
        u64 out[3] = {guard, ~guard, guard};
        for (unsigned j = 0; j < 336; ++j) keys[j] = paint;
        for (unsigned j = 0; j < 3; ++j)
          for (unsigned k = 0; k < 48; ++k) keys[16+j*stride+k] = v->entries[j][8+k];
        for (unsigned j = 0; j < 336; ++j) original[j] = keys[j];
        for (unsigned j = 0; j < 96; ++j) indices[j] = paint;
        store(indices+8, offset+8*v->count);
        store(indices+16, offset);
        store(indices+24, v->count);
        for (unsigned j = 0; j < v->count; ++j) store(indices+8+offset+j*8, v->indices[j]);
        for (unsigned j = 0; j < 96; ++j) before[j] = indices[j];
        if (mode >= 2) for (unsigned j = 0; j < v->count; ++j) {
          u64 i = v->indices[j];
          if (i >= 3) break;
          int bad = v->entries[i][0] == 2;
          for (unsigned k = 0; k < (bad ? 56 : 152); ++k) want[16+base+i*152+k] = v->entries[i][k];
          if (bad) break;
        }
        for (unsigned j = 0; j < 128; ++j)
          signature[j] = j >= 16 && j < 112 ? v->signature[j-16] : paint;
        for (unsigned j = 0; j < sizeof(work); ++j) work[j] = paint;
        prepare(msg, offset, v->m, paint);
        store(work + 16, size);
        abi_ctx ctx;
        ctx.fn = (u64)crypto_bls_fast_aggregate_verify_cached;
        ctx.arg[0] = (u64)(keys+16);
        ctx.arg[1] = (u64)(indices+8);
        ctx.arg[2] = (u64)(cache+16);
        ctx.arg[3] = (u64)msg;
        ctx.arg[4] = (u64)(signature+16);
        ctx.more[0] = (u64)(work+16);
        ctx.more[1] = (u64)(out+1);
        ctx.paint = 8192;
        abi_call(&ctx);
        if (ctx.fault != 0) return 1;
        if (!ctx.stack || ctx.stack > STACK_BYTES) return 2;
        if (ctx.status != (mode < 2)) return 9;
        if (out[1] != (mode < 2 ? ~guard : v->valid)) return 3;
        if (out[0] != guard || out[2] != guard) return 4;
        for (unsigned j = 0; j < 336; ++j) if (keys[j] != original[j]) return 5;
        for (unsigned j = 0; j < 96; ++j) if (indices[j] != before[j]) return 11;
        for (unsigned j = 0; j < 544; ++j) if (cache[j] != want[j]) return 12;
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
        with tempfile.TemporaryDirectory(prefix="bls-fast-aggregate-verify-cached-") as temp:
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
            return f"{profile}: {8 * len(vectors)} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
