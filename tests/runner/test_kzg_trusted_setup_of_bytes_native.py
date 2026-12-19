#!/usr/bin/env python3
"""Exercise KZG setup sizes, malformed points and bit-reversed layouts on five profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bls_core_verify_native import GX, GY, P, public_key
from test_bls_g2_uncompress_native import ROOT, R, affine_vectors, compress


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 1888, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 1888, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 2016, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 2016, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 2144, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def source():
    point, xy = next(affine_vectors())
    def abi(coords):
        return b"".join(x.to_bytes(48, "little") for x in coords)
    arrays = {
        "g1bytes": public_key(GY),
        "g2bytes": bytes(compress(point, xy)),
        "g1": abi((GX * R % P, GY * R % P, R)),
        "g2": abi(xy + (R, 0)),
        "zero1": abi((R, R, 0)),
        "zero2": abi((R, 0, R, 0, 0, 0)),
    }
    constants = "".join("static const unsigned char %s[] = {%s};\n" %
                        (k, ",".join(map(str, v))) for k, v in arrays.items())
    return constants + r"""
typedef unsigned long long u64;
typedef unsigned char byte;
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
extern u64 crypto_kzg_trusted_setup_of_bytes(const void *, const void *, const void *, void *);

enum { N = 196608, M = 6240, S = 1198368 };
static byte a[N+80], b[N+80], c[M+80], out[S+32], copy[2*N+M+240];
static abi_ctx ctx;

static void put(byte *p, u64 x) {
  for (unsigned i=0; i<8; ++i) p[i]=(byte)(x>>(8*i));
}

static void prepare(byte *p, unsigned n, unsigned width, int delta, unsigned offset, byte paint) {
  for (unsigned i=0; i<n+80; ++i) p[i]=paint;
  put(p,n+80); put(p+8,offset); put(p+16,n+delta);
  for (unsigned i=0; i<n; ++i) p[offset+i]=(i%width ? 0 : 192);
}

static int differs(const byte *p, const byte *q, unsigned n) {
  for (unsigned i=0; i<n; ++i) if (p[i]!=q[i]) return 1;
  return 0;
}

static int run(void) {
  for (unsigned mode=0; mode<2; ++mode) {
    unsigned offset=mode ? 56 : 24;
    byte paint=mode ? 165 : 90;
    for (unsigned k=0; k<14; ++k) {
      prepare(a,N,48,(k==1)-(k==0),offset,paint);
      prepare(b,N,48,(k==3)-(k==2),offset,paint);
      prepare(c,M,96,(k==5)-(k==4),offset,paint);
      if (k==6 || k==7) a[offset+(k==6 ? 0 : N-1)]=1;
      if (k==8 || k==9) b[offset+(k==8 ? 0 : N-1)]=1;
      if (k==10 || k==11) c[offset+(k==10 ? 0 : M-1)]=1;
      if (k==13) {
        for (unsigned j=0; j<48; ++j) {
          a[offset+48+j]=g1bytes[j];
          a[offset+48*1536+j]=g1bytes[j];
          b[offset+48*4095+j]=g1bytes[j];
        }
        for (unsigned j=0; j<96; ++j) c[offset+96*64+j]=g2bytes[j];
      }
      for (unsigned j=0; j<N+80; ++j) {copy[j]=a[j];copy[N+80+j]=b[j];}
      for (unsigned j=0; j<M+80; ++j) copy[2*N+160+j]=c[j];
      for (unsigned j=0; j<S+32; ++j) out[j]=paint;
      ctx.fn=(u64)crypto_kzg_trusted_setup_of_bytes;
      ctx.arg[0]=(u64)a; ctx.arg[1]=(u64)b; ctx.arg[2]=(u64)c; ctx.arg[3]=(u64)(out+16);
      ctx.paint=4096;
      abi_call(&ctx);
      if (ctx.fault) return 1;
      if (!ctx.stack || ctx.stack>STACK_BYTES) return 2;
      if (ctx.status!=(k<12 ? 21 : 0)) return 3;
      if (differs(a,copy,N+80) || differs(b,copy+N+80,N+80) || differs(c,copy+2*N+160,M+80)) return 4;
      for (unsigned j=0; j<16; ++j)
        if (out[j]!=paint || out[S+16+j]!=paint) return 5;
      if (k<6) for (unsigned j=16; j<S+16; ++j) if (out[j]!=paint) return 6;
      if (k<12) continue;
      for (unsigned i=0; i<4096; ++i) {
        if (differs(out+16+i*144,k==13 && (i==2048 || i==6) ? g1 : zero1,144)) return 7;
        if (differs(out+16+589824+i*144,k==13 && i==4095 ? g1 : zero1,144)) return 8;
      }
      for (unsigned i=0; i<65; ++i)
        if (differs(out+16+1179648+i*288,k==13 && i==64 ? g2 : zero2,288)) return 9;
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
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    build = parser.parse_args().build


    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="kzg-trusted-setup-of-bytes-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            cfile.write_text(source().replace("STACK_BYTES", str(stack)))
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(build / platform / archive), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {2 * 14} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
