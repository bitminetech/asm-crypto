#!/usr/bin/env python3
"""Check blob verification validation order, verdict, scratch limits and the six-argument ABI."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_core_verify_native import GX, GY, P
from test_bls_g2_uncompress_native import ROOT, R, affine_vectors


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 3824, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 3824, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 4048, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 4048, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 4176, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def cases():
    zero, one = bytes(32), (1).to_bytes(32, "big")
    bad = (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001).to_bytes(32, "big")
    inf, invalid = b"\xc0" + bytes(47), bytes(48)
    g = (GX | 1 << 383).to_bytes(48, "big")
    need = 2097152
    # Constant blobs have y equal to every field element, independently of z.
    # An infinity proof therefore succeeds exactly when C = yG.
    return [
        (inf, zero, 4096, inf, need, 0, 1),
        (g, one, 4096, inf, need, 0, 1),
        (g, zero, 4096, inf, need, 0, 0),
        (inf, one, 4096, inf, need+8, 0, 0),
        (g, bad, 0, invalid, need, 10, 0),
        (g, bad, 4095, invalid, need, 10, 0),
        (inf, bad, 2048, invalid, need, 10, 0),
        (invalid, bad, 0, invalid, need, 13, 0),
        (invalid, zero, 4096, g, need, 13, 0),
        (g, zero, 4096, invalid, need, 14, 0),
        (inf, one, 4096, invalid, need, 14, 0),
        (inf, bytes([255])*32, 4095, inf, need, 10, 0),
        (g, bad, 1, g, need, 10, 0),
        (invalid, bad, 0, invalid, 8, 1, 0),
        (g, zero, 4096, g, need-8, 1, 0),
    ]


def source(vectors):
    _, xy = next(affine_vectors())

    def point(k, degree):
        x, y = ((GX * R % P,), (GY * R % P,)) if degree == 1 else (xy[:2], xy[2:])
        one = (R,) + (0,) * (degree-1)
        coords = x + tuple(k*t % P for t in y) + one if k else one + one + (0,) * degree
        return b"".join(t.to_bytes(48, "little") for t in coords)

    def array(data):
        return "{" + ",".join(map(str, data)) + "}"

    rows = ["{%s,%s,%s,%s,%d,%d,%d}" % (array(c), array(field), index, array(p), n, st, ok)
            for c, field, index, p, n, st, ok in vectors]
    return r"""
typedef unsigned long long u64;
typedef unsigned char byte;
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern u64 crypto_kzg_verify_blob_kzg_proof(const void *, const void *, const void *, const void *,
                                       void *, void *);
extern void abi_call(abi_ctx *);
static const struct vector {byte c[48], field[32]; u64 index; byte proof[48]; u64 size, status, valid;} vectors[] = {
VECTORS
};
static const byte g1[] = FIRST;
static const byte g2[] = SECOND;
static byte blob[131072] __attribute__((aligned(16)));
static byte settings[1198368] __attribute__((aligned(16)));
static byte scratch[2097184] __attribute__((aligned(16)));
static u64 result[3];
static abi_ctx ctx;

static int run(void) {
  for (unsigned j=0; j<1179648; ++j) settings[j]=g1[j%144];
  for (unsigned j=1179648; j<1198368; ++j) settings[j]=g2[(j-1179648)%288];
  for (unsigned i=0; i<sizeof(vectors)/sizeof(*vectors); ++i) {
    const struct vector *v = &vectors[i];
    for (unsigned mode=0; mode<2; ++mode) {
      byte paint=mode ? 165 : 90;
      unsigned off=mode ? 8 : 16;
      for (unsigned j=0; j<sizeof(scratch); ++j) scratch[j]=paint;
      for (unsigned j=0; j<8; ++j) scratch[off+j]=(byte)(v->size >> (8*j));
      result[0]=result[1]=result[2]=0xa1b2c3d4e5f67890ULL;
      ctx.fn=(u64)crypto_kzg_verify_blob_kzg_proof;
      for (unsigned j=0; j<sizeof(blob); ++j)
        blob[j]=(v->index==4096 || j/32==v->index) ? v->field[j%32] : 0;
      ctx.arg[0]=(u64)settings; ctx.arg[1]=(u64)blob; ctx.arg[2]=(u64)v->c;
      ctx.arg[3]=(u64)v->proof; ctx.arg[4]=(u64)(scratch+off);
      ctx.more[0]=(u64)(result+1);
      ctx.paint=8192;
      abi_call(&ctx);
      for (unsigned j=0; j<sizeof(blob); ++j)
        if (blob[j]!=((v->index==4096 || j/32==v->index) ? v->field[j%32] : 0)) return 3;
      if (ctx.fault) return 1;
      if (!ctx.stack || ctx.stack>STACK_BYTES) return 2;
      if (ctx.status!=v->status) return 10+i;
      if (result[1]!=(v->status ? result[0] : v->valid)) return 40+i;
      if (result[0]!=0xa1b2c3d4e5f67890ULL || result[2]!=result[0]) return 4;
      for (unsigned j=0; j<sizeof(scratch); ++j) {
        if ((j<off || j>=off+v->size) && scratch[j]!=paint) return 5;
        if (j>=off && j<off+8 && scratch[j]!=(byte)(v->size >> (8*(j-off)))) return 6;
        if (v->status==1 && j>=off+8 && scratch[j]!=paint) return 7;
      }
    }
  }
  for (unsigned j=0; j<1179648; ++j) if (settings[j]!=g1[j%144]) return 8;
  for (unsigned j=1179648; j<1198368; ++j) if (settings[j]!=g2[(j-1179648)%288]) return 9;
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
""".replace("FIRST", array(point(1, 1))).replace("SECOND", array(point(1, 2))).replace("VECTORS", ",\n".join(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    build = parser.parse_args().build
    vectors = list(cases())

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="kzg-verify-blob-kzg-proof-") as temp:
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
            return f"{profile}: {2 * len(vectors)} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
