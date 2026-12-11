#!/usr/bin/env python3
"""Test direct point multiplication, including unsigned scalars and scaled inputs."""

import argparse
import random
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from test_ed25519_fe_freeze_standard_native import globalize_elf_symbol
from test_ed25519_point_add_native import BASE, D, P, TARGETS, add, words

ROOT = Path(__file__).resolve().parents[2]
POINT_MUL = "crypto_ed25519_point_mul"
# The x86 abi_call paint starts above the eight-byte return-address slot.
STACK = {"x86_64": 1168, "arm64": 1216, "riscv64": 1248}


def affine_mul(scalar, point):
    result = (0, 1)
    for _ in range(scalar.bit_length()):
        if scalar & 1:
            result = add(result, point)
        point = add(point, point)
        scalar >>= 1
    return result


def extended_mul(scalar, point):
    result = (0, 1, 1, 0)
    u, v, w, t = point
    for i in reversed(range(256)):
        x, y, z, _ = result
        a, b = x*x % P, y*y % P
        h = a+b
        e, g = h - (x+y)**2, a-b
        f = 2*z*z+g
        result = tuple(n % P for n in (e*f, g*h, f*g, e*h))
        if scalar >> i & 1:
            x, y, z, s = result
            a, b, c, d = (y-x)*(v-u), (y+x)*(v+u), 2*D*s*t, 2*z*w
            e, f, g, h = b-a, d-c, d+c, b+a
            result = tuple(n % P for n in (e*f, g*h, f*g, e*h))
    return result


def cases():
    rng = random.Random(0xED25519256)
    sqrt_minus_one = pow(2, (P-1)//4, P)
    points = [(0, 1), (0, P-1), (sqrt_minus_one, 0), (P-sqrt_minus_one, 0), BASE]
    for _ in range(8):
        points.append(add(points[-1], BASE))
    for x, y in points:
        for scalar in [0, 1, 2, 3, 2**255-1, 2**255, 2**255+1, 2**256-1,
                       *[rng.getrandbits(256) for _ in range(8)]]:
            expected = affine_mul(scalar, (x, y))
            for z, lifted in [(1, False), (P-1, True), (rng.randrange(1, P), True)]:
                point = tuple(n % P + (P if lifted else 0) for n in (x*z, y*z, z, x*y*z))
                result = extended_mul(scalar, point)
                a, b, c, d = result
                assert c and a*b % P == c*d % P
                inverse = pow(c, -1, P)
                assert (a*inverse % P, b*inverse % P) == expected
                yield (scalar,), point, result


PROGRAM = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t crypto_ed25519_point_mul(const uint64_t *, const uint64_t *, uint64_t *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_record;
extern void abi_call(abi_record *);

static const uint64_t prime[4] = PRIME;
static const struct { uint64_t scalar[4], point[16], expected[16]; } cases[] = { CASES };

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
    uint64_t max_stack = 0;
    for (unsigned i = 0; i < sizeof(cases)/sizeof(cases[0]); ++i) {
        uint64_t first[16];
        for (unsigned pat = 0; pat < 2; ++pat) {
            uint64_t scalar[4], point[16], output[18];
            memset(output, pat ? 0xa5 : 0x5a, sizeof output);
            const uint64_t sentinel = output[0];
            memcpy(scalar, cases[i].scalar, sizeof scalar);
            memcpy(point, cases[i].point, sizeof point);
            abi_record call = {
                .fn = (uintptr_t)crypto_ed25519_point_mul,
                .arg = {(uintptr_t)scalar, (uintptr_t)point, (uintptr_t)(output + 1)},
                .paint = 2048,
            };
            abi_call(&call);
            if (call.stack > max_stack)
                max_stack = call.stack;
            if (call.status || call.fault || call.stack > STACK ||
                memcmp(scalar, cases[i].scalar, sizeof scalar) ||
                memcmp(point, cases[i].point, sizeof point) ||
                output[0] != sentinel || output[17] != sentinel ||
                (pat && memcmp(first, output + 1, sizeof first))) {
                fprintf(stderr, "multiplication vector %u, pattern %u, status %llu, ABI %llx, stack %llu\n",
                        i, pat, (unsigned long long)call.status, (unsigned long long)call.fault,
                        (unsigned long long)call.stack);
                return 1;
            }
            memcpy(first, output + 1, sizeof first);
            for (unsigned j = 0; j < 4; ++j)
                reduce(output + 1 + 4*j);
            if (memcmp(output + 1, cases[i].expected, sizeof first)) {
                fprintf(stderr, "multiplication vector %u differs after reduction\n", i);
                return 1;
            }
        }
    }
    printf("PASS %zu direct point multiplications with two output patterns, stack %llu/%d bytes\n",
           sizeof(cases)/sizeof(cases[0]), (unsigned long long)max_stack, STACK);
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--isa", choices=TARGETS, default="x86_64")
    args = parser.parse_args()
    source = PROGRAM.replace("PRIME", words((P,))).replace("STACK", str(STACK[args.isa])).replace(
        "CASES", ",\n".join("{" + ",".join(map(words, case)) + "}" for case in cases()))
    target, march, emulator = TARGETS[args.isa]
    with TemporaryDirectory(prefix="ed25519-point-mul-") as working:
        temp = Path(working)
        (temp / "test.c").write_text(source)
        variants = [""] if args.isa == "riscv64" else ["", "-sha"]
        for suffix in variants:
            archive = (args.build / f"linux-{args.isa}" / f"libasm-crypto{suffix}.a").resolve()
            subprocess.run(["llvm-ar", "x", str(archive), "ed25519.o"], cwd=temp, check=True)
            globalize_elf_symbol(temp / "ed25519.o", POINT_MUL)
            subprocess.run(["clang", f"--target={target}", march, "-O2", "-Wall", "-Wextra",
                            "-Werror", "-static", "-fuse-ld=lld", "test.c",
                            "-I", str(ROOT / "platform/linux"),
                            str(ROOT / f"tests/runner/abi_{args.isa}.s"),
                            "ed25519.o", str(archive), "-o", "test"], cwd=temp, check=True)
            print(f"linux-{args.isa}{suffix}", flush=True)
            subprocess.run([*emulator, "./test"], cwd=temp, check=True)


if __name__ == "__main__":
    main()
