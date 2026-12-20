#!/usr/bin/env python3
"""Run the Lean and EthLib checked Fp2 vectors with disjoint and aliased outputs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp2_add_standard_vectors import TARGETS
from check_bls_fp_neg_standard_vectors import ROOT, globalize, limbs

NAMES = {"add": "Add", "sub": "Sub", "mul_nr": "MulNr", "neg": "Neg"}


def vectors(op, directory):
    # Evaluate the actual vector table after Lean has proved its expected values.
    source = (ROOT / f"tests/runner/lean/BlsFp2{NAMES[op]}Vectors.lean").read_text()
    if op in ("mul_nr", "neg"):
        row = "(a, expected)"
        right = "(0, 0)"
    else:
        row = "(a, b, expected)"
        right = "b.values"
    file = directory / "Inputs.lean"
    file.write_text(source + f"""
def main : IO Unit := do
  for {row} in vectors do
    let b : Nat × Nat := {right}
    IO.println s!"{{a.values.1}} {{a.values.2}} {{b.1}} {{b.2}} {{expected.1}} {{expected.2}}"
""")
    result = subprocess.run(["lake", "env", "lean", "--tstack=400000", "--run", file],
                            text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise ValueError(result.stdout)
    log = result.stdout
    rows = []
    for line in log.splitlines():
        a, b, c, d, x, y = map(int, line.split())
        rows.append("{{%s}, {%s}, {%s}}" % tuple(
            ", ".join(map(limbs, pair)) for pair in ((a, b), (c, d), (x, y))))
    if len(rows) != (6 if op == "mul_nr" else 5):
        raise ValueError("incomplete Fp2 reference vector table")
    return rows


HARNESS = r"""
typedef unsigned long long u64;
extern void LEAF(u64 *, const u64 *BARG);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
void crypto_sha256(void) { __builtin_trap(); }
static const struct { u64 a[12], b[12], want[12]; } rows[] = { ROWS };

static int run(void) {
  const u64 guard = 0xd9fb83aebbe2237cULL;
  for (unsigned j = 0; j < sizeof(rows)/sizeof(rows[0]); ++j)
    for (unsigned alias = 0; alias < LAYOUTS; ++alias) {
      u64 buf[3][14];
      for (unsigned i = 0; i < 3; ++i) buf[i][0] = buf[i][13] = guard;
      for (unsigned i = 0; i < 12; ++i) {
        buf[0][1+i] = ~rows[j].want[i];
        buf[1][1+i] = rows[j].a[i];
        buf[2][1+i] = rows[j].b[i];
      }
      abi_ctx ctx;
      ctx.fn = (u64)LEAF;
      ctx.arg[0] = (u64)&buf[alias][1];
      ctx.arg[1] = (u64)&buf[1][1];
      ctx.arg[2] = (u64)&buf[2][1];
      ctx.arg[3] = ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
      ctx.paint = 4096;
      abi_call(&ctx);
      if (ctx.fault || ctx.stack > LIMIT) return 1;
      for (unsigned i = 0; i < 12; ++i) {
        if (buf[alias][1+i] != rows[j].want[i]) return 2;
        if (alias != 1 && buf[1][1+i] != rows[j].a[i]) return 3;
        if (alias != 2 && buf[2][1+i] != rows[j].b[i]) return 4;
      }
      for (unsigned i = 0; i < 3; ++i)
        if (buf[i][0] != guard || buf[i][13] != guard) return 5;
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


def run(op):
    leaf = "crypto_bls_fp2_neg_legacy" if op == "neg" else f"crypto_bls_fp2_{op}_compat"
    unary = op in ("mul_nr", "neg")
    layouts = 2 if unary else 3
    # Include the x86 return address pushed by the ABI harness.
    limits = {"mul_nr": (120, 144, 160), "neg": (120, 0, 160)}.get(op, (72, 0, 112))
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rows = vectors(op, directory)
        source = (HARNESS.replace("LEAF", leaf).replace("BARG", "" if unary else ", const u64 *")
                  .replace("ROWS", ",\n".join(rows)).replace("LAYOUTS", str(layouts)))

        def execute(target):
            profile, isa, march, _, triple, member, runner = target
            exe = directory / profile
            limit = limits[("x86_64", "arm64", "riscv64").index(isa)]
            cfile = exe.with_suffix(".c")
            cfile.write_text(source.replace("LIMIT", str(limit)))
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            path = ROOT / "build" / profile.removesuffix("-sha") / archive
            obj = exe.with_suffix(".o")
            obj.write_bytes(globalize(subprocess.check_output(["llvm-ar", "p", path, member]), leaf.encode()))
            subprocess.run(["clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                            "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                            "-I" + str(ROOT / "platform/linux"), cfile, ROOT / f"tests/runner/abi_{isa}.s",
                            obj, "-o", exe], check=True)
            subprocess.run([*runner, exe], check=True)
            return f"{profile}: {len(rows) * layouts} {leaf} ABI vectors passed"

        with ThreadPoolExecutor(max_workers=5) as pool:
            for result in pool.map(execute, TARGETS):
                print(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", choices=NAMES)
    run(parser.parse_args().op)
