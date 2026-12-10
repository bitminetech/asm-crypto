#!/usr/bin/env python3
"""Check staged private doubling ABI on each Linux ISA with independent Fp vectors."""
import pathlib, subprocess, tempfile
import check_bls_fp_add_standard_vectors as util

util.SYMBOL = b"crypto_bls_g1_double_standard"
P = util.P
R = (1 << 384) % P

def expected(x, y, z):
    if z == 0:
        return x, y, z
    a, b = x*x % P, y*y % P
    c = b*b % P
    d = 2*((x+b)**2-a-c) % P
    e = 3*a % P
    return (e*e-2*d) % P, (e*(d-(e*e-2*d))-8*c) % P, 2*y*z % P

def encoded(v):
    return ", ".join(util.limbs(n*R % P) for n in v)

gx = int("17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb", 16)
gy = int("08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1", 16)
assert (gy*gy-gx*gx*gx-4) % P == 0
vectors = [(gx,gy,1), (gx,P-gy,1), (gx*4%P, gy*8%P, 2), (0,0,0), (1,2,0), (1,2,1), (3,4,5), (P-1,P-2,P-3), (1234567,7654321,11)]
rows = ",\n".join("{{%s}, {%s}}" % (encoded(v), encoded(expected(*v))) for v in vectors)
source = r"""
typedef unsigned long long u64;
extern u64 crypto_bls_g1_double_standard(const u64 *, u64 *);
void crypto_sha256(void) { __builtin_trap(); }
struct vector { u64 in[18], expected[18]; };
static const struct vector vectors[] = { ROWS };
static int run(void) {
 for (unsigned k=0; k<sizeof(vectors)/sizeof(vectors[0]); ++k) {
  u64 in[18], out[20];
  for (unsigned i=0;i<18;++i) in[i]=vectors[k].in[i];
  for (unsigned i=0;i<20;++i) out[i]=0xdeadbeef12345678ULL;
  u64 status=crypto_bls_g1_double_standard(in,out+1);
  if (status || out[0]!=0xdeadbeef12345678ULL || out[19]!=0xdeadbeef12345678ULL) return 1+k;
  for (unsigned i=0;i<18;++i) if (in[i]!=vectors[k].in[i] || out[i+1]!=vectors[k].expected[i]) return 16+k;
 }
 return 0;
}
#if defined(__x86_64__)
__attribute__((force_align_arg_pointer))
#endif
void _start(void) {
 long result=run();
#if defined(__x86_64__)
 __asm__ volatile("syscall" : : "a"(60L), "D"(result) : "rcx", "r11", "memory");
#elif defined(__aarch64__)
 register long x0 __asm__("x0")=result; register long x8 __asm__("x8")=93;
 __asm__ volatile("svc 0" : : "r"(x0), "r"(x8) : "memory");
#else
 register long a0 __asm__("a0")=result; register long a7 __asm__("a7")=93;
 __asm__ volatile("ecall" : : "r"(a0), "r"(a7) : "memory");
#endif
 __builtin_unreachable();
}
""".replace("ROWS",rows)
root=pathlib.Path(__file__).resolve().parents[2]
with tempfile.TemporaryDirectory(prefix="g1-double-standard-") as tmp:
 tmp=pathlib.Path(tmp); c=tmp/"vectors.c"; c.write_text(source)
 for platform,triple,runner,member in [("linux-x86_64","x86_64-linux-gnu",[],"bls12381.o"),("linux-x86_64","x86_64-linux-gnu",["qemu-x86_64", "-cpu", "max"],"bls12381x.o"),("linux-arm64","aarch64-linux-gnu",["qemu-aarch64"],"bls12381.o"),("linux-riscv64","riscv64-linux-gnu",["qemu-riscv64"],"bls12381.o")]:
  obj=tmp/"bls.o"; obj.write_bytes(util.globalize((root/"build"/platform/member).read_bytes())); exe=tmp/"vectors"
  subprocess.run(["clang","--target="+triple,"-fuse-ld=lld","-O2","-Werror","-ffreestanding","-fno-builtin","-nostdlib","-static","-Wl,-e,_start",str(c),str(obj),"-o",str(exe)],check=True)
  subprocess.run(runner+[str(exe)],check=True)
  print(platform+"/"+member+": staged ABI passed %d vectors"%len(vectors),flush=True)
