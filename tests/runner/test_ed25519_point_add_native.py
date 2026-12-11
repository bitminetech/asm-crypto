#!/usr/bin/env python3
"""Exercise the linked Ed25519 addition entry on native and emulated Linux."""
import argparse
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

from test_ed25519_fe_freeze_standard_native import globalize_elf_symbol

ROOT = Path(__file__).resolve().parents[2]
P = 2**255 - 19
D = -121665 * pow(121666, -1, P) % P
BASE = (
    15112221349535400772501151409588531511454012693041857206046113283949847762202,
    4 * pow(5, -1, P) % P,
)
POINT_ADD = "crypto_ed25519_point_add"
TARGETS = {
    "x86_64": ("x86_64-linux-gnu", "-march=x86-64", []),
    "arm64": ("aarch64-linux-gnu", "-march=armv8-a", ["qemu-aarch64"]),
    "riscv64": ("riscv64-linux-gnu", "-march=rv64gc", ["qemu-riscv64"]),
}


def add(left, right):
    x, y = left
    u, v = right
    k = D * x * y * u * v
    return ((x*v + u*y) * pow(1+k, -1, P) % P,
            (y*v + x*u) * pow(1-k, -1, P) % P)


def cases():
    rng = random.Random(0xed25519)
    sqrt_minus_one = pow(2, (P-1)//4, P)
    points = [(0, 1), (0, P-1), (sqrt_minus_one, 0), (P-sqrt_minus_one, 0)]
    points.append(BASE)
    for _ in range(63):
        points.append(add(points[-1], BASE))
    pairs = [(p, q) for p in points[:4] for q in points[:4]]
    pairs += [(p, q) for p in points for q in (p, (-p[0] % P, p[1]), rng.choice(points))]
    for (x, y), (u, v) in pairs:
        for z, w in [(1, 1), (P-1, 1), (rng.randrange(1, P), rng.randrange(1, P))]:
            left = tuple(t % P + rng.randrange(2)*P for t in (x*z, y*z, z, x*y*z))
            right = tuple(t % P + rng.randrange(2)*P for t in (u*w, v*w, w, u*v*w))
            X, Y, Z, T = left
            U, V, W, S = right
            a = (Y-X)*(V-U) % P
            b = (Y+X)*(V+U) % P
            c = 2*D*T*S % P
            d = 2*Z*W % P
            e, f, g, h = b-a, d-c, d+c, b+a
            wanted = tuple(t % P for t in (e*f, g*h, f*g, e*h))
            wx, wy, wz, wt = wanted
            assert wz and wx*wy % P == wz*wt % P
            inverse = pow(wz, -1, P)
            assert (wx*inverse % P, wy*inverse % P) == add((x,y), (u,v))
            yield left, right, wanted


def words(point):
    return "{" + ",".join(f"UINT64_C(0x{v >> (64*i) & (2**64-1):016x})"
                          for v in point for i in range(4)) + "}"


PROGRAM = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t crypto_ed25519_point_add(const uint64_t *, const uint64_t *, uint64_t *);
static const uint64_t prime[4] = PRIME;
static const struct { uint64_t left[16], right[16], expected[16]; } cases[] = { CASES };

/* Any four-word value is below 3p. Two conditional subtractions suffice. */
static void reduce(uint64_t *value) {
    for (int round = 0; round < 2; ++round) {
        uint64_t remainder[4], borrow = 0;
        for (int j = 0; j < 4; ++j) {
            uint64_t subtrahend = prime[j] + borrow;
            remainder[j] = value[j] - subtrahend;
            borrow = value[j] < prime[j] || (borrow && value[j] == prime[j]);
        }
        if (!borrow)
            memcpy(value, remainder, sizeof remainder);
    }
}

int main(void) {
    for (unsigned i = 0; i < sizeof(cases)/sizeof(cases[0]); ++i) {
        uint64_t first[16];
        for (unsigned pat = 0; pat < 2; ++pat) {
            uint64_t left[16], right[16], output[18];
            memset(output, pat ? 0xa5 : 0x5a, sizeof output);
            const uint64_t sentinel = output[0];
            memcpy(left, cases[i].left, sizeof left);
            memcpy(right, cases[i].right, sizeof right);
            uint64_t status = crypto_ed25519_point_add(left, right, output + 1);
            if (status || memcmp(left, cases[i].left, sizeof left) ||
                memcmp(right, cases[i].right, sizeof right) ||
                output[0] != sentinel || output[17] != sentinel ||
                (pat && memcmp(first, output + 1, sizeof first))) {
                fprintf(stderr, "addition vector %u, pattern %u, status %llu\n",
                        i, pat, (unsigned long long)status);
                return 1;
            }
            memcpy(first, output + 1, sizeof first);
            for (unsigned j = 0; j < 4; ++j)
                reduce(output + 1 + 4*j);
            if (memcmp(output + 1, cases[i].expected, sizeof first)) {
                fprintf(stderr, "addition vector %u differs after reduction\n", i);
                return 1;
            }
        }
    }
    printf("PASS %zu direct point additions with two initial output patterns\n",
           sizeof(cases)/sizeof(cases[0]));
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--isa", choices=TARGETS, default="x86_64")
    args = parser.parse_args()
    source = PROGRAM.replace("PRIME", words((P,))).replace(
        "CASES", ",\n".join("{" + words(p) + "," + words(q) + "," + words(r) + "}" for p, q, r in cases()))
    target, march, emulator = TARGETS[args.isa]
    with TemporaryDirectory(prefix="ed25519-point-add-") as working:
        temp = Path(working)
        (temp / "test.c").write_text(source)
        variants = [""] if args.isa == "riscv64" else ["", "-sha"]
        for suffix in variants:
            archive = (args.build / f"linux-{args.isa}" / f"libasm-crypto{suffix}.a").resolve()
            subprocess.run(["llvm-ar", "x", str(archive), "ed25519.o"], cwd=temp, check=True)
            globalize_elf_symbol(temp / "ed25519.o", POINT_ADD)
            subprocess.run(["clang", f"--target={target}", march, "-O2", "-Wall", "-Wextra",
                            "-Werror", "-static", "-fuse-ld=lld", "test.c",
                            "ed25519.o", str(archive), "-o", "test"], cwd=temp, check=True)
            print(f"linux-{args.isa}{suffix}", flush=True)
            subprocess.run([*emulator, "./test"], cwd=temp, check=True)


if __name__ == "__main__":
    main()
