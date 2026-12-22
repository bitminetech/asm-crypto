#!/usr/bin/env python3
"""Compare complete instruction and memory traces on the linked P-256 images."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_modular_pow_linked_images import SIZES, region, relink, require
from check_secp256k1_mod_pow_vectors import cases


def profiles(build, scratch, isa):
    for system in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
        directory = build / f"{system}-{isa}"
        for tag in (("",) if isa == "riscv64" else ("", "-sha")):
            profile = directory.name + tag
            if system == "macos":
                binary = scratch / profile
                relink(isa, system, directory / f"libasm-crypto{tag}.a", binary,
                       "_crypto_p256_public_key", "ld.lld", "lld-link", "ld64.lld")
            else:
                binary = directory / ("runner" + tag + (".exe" if system == "windows" else ""))
            yield profile, system, binary


def target(isa):
    import unicorn as uc
    from unicorn import x86_const as x, arm64_const as a, riscv_const as r
    if isa == "x86_64":
        return (uc.UC_ARCH_X86, uc.UC_MODE_64, [x.UC_X86_REG_RDI, x.UC_X86_REG_RSI, x.UC_X86_REG_RDX,
                x.UC_X86_REG_RCX], x.UC_X86_REG_RSP, None, x.UC_X86_REG_RAX, x.UC_X86_REG_RIP)
    if isa == "arm64":
        return (uc.UC_ARCH_ARM64, uc.UC_MODE_ARM, [a.UC_ARM64_REG_X0 + i for i in range(4)],
                a.UC_ARM64_REG_SP, a.UC_ARM64_REG_LR, a.UC_ARM64_REG_X0, a.UC_ARM64_REG_PC)
    return (uc.UC_ARCH_RISCV, uc.UC_MODE_RISCV64, [r.UC_RISCV_REG_A0 + i for i in range(4)],
            r.UC_RISCV_REG_SP, r.UC_RISCV_REG_RA, r.UC_RISCV_REG_A0, r.UC_RISCV_REG_PC)


def run(isa, code, row, fill, op):
    import unicorn as uc
    arch, mode, regs, sp, lr, result, pc = target(isa)
    vm = uc.Uc(arch, mode)
    start, stop, data, top = 0x80000000, 0x8000f000, 0x80010000, 0x80020000
    vm.mem_map(start, data - start, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
    vm.mem_map(data, top - data, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    for offset, image in code:
        vm.mem_write(start + offset, image)
    base, e, (m, inv, one, r2), answer = row
    args = (data, data + 32, data + 64, data + 168)
    vm.mem_write(data, b"".join(i.to_bytes(n, "little") for i, n in
                 ((base, 32), (e, 32), (m, 32), (inv, 8), (one, 32), (r2, 32))))
    vm.mem_write(args[-1], bytes([fill]) * 32)
    vm.mem_write(top - 4096, bytes([fill]) * 4096)
    for reg, ptr in zip(regs, args):
        vm.reg_write(reg, ptr)
    if lr is None:
        vm.mem_write(top - 8, stop.to_bytes(8, "little"))
        vm.reg_write(sp, top - 8)
    else:
        vm.reg_write(lr, stop)
        vm.reg_write(sp, top)
    events = []
    reserve = {"arm64": 192, "x86_64": 216, "riscv64": 240}
    if op != "pow":
        reserve = {"arm64": 0, "x86_64": 56 if op == "mul" else 8, "riscv64": 32 if op == "mul" else 0}
    minimum = top - reserve[isa]

    def access(_, kind, addr, size, value, user):
        require(minimum <= addr <= top - size or args[-1] <= addr <= args[-1] + 32 - size or
                (kind == uc.UC_MEM_READ and data <= addr <= args[-1] - size), "outside permitted data")
        events.append((kind, addr, size))

    def step(_, addr, size, user):
        require(any(start + off <= addr <= start + off + len(raw) - size for off, raw in code),
                "outside linked exponentiation and multiplication")
        events.append((0, addr, size))

    vm.hook_add(uc.UC_HOOK_CODE, step)
    vm.hook_add(uc.UC_HOOK_MEM_READ | uc.UC_HOOK_MEM_WRITE, access)
    vm.emu_start(start, stop, count=500000)
    require(vm.reg_read(pc) == stop and vm.reg_read(result) == 0 and vm.reg_read(sp) == top,
            "wrong return address, status or stack")
    require(vm.mem_read(args[-1], 32) == answer.to_bytes(32, "little"), "incorrect Montgomery output")
    return events


def check(build, op):
    rows = list(cases("p256", op))
    with TemporaryDirectory() as directory:
        for isa in ("x86_64", "arm64", "riscv64"):
            for profile, system, binary in profiles(build, Path(directory), isa):
                widths = {"pow": SIZES, "mul": {"x86_64": 973, "arm64": 896, "riscv64": 1164},
                          "add": {"x86_64": 110, "arm64": 96, "riscv64": 236},
                          "sub": {"x86_64": 103, "arm64": 92, "riscv64": 198}}
                entry, wrapper = region(system, binary, isa, "crypto_p256_mod_" + op, widths[op][isa], "llvm-nm")
                code = [(0, wrapper)]
                if op == "pow":
                    child, mul = region(system, binary, isa, "crypto_p256_mod_mul", widths["mul"][isa], "llvm-nm")
                    code.append((child - entry, mul))
                for case in (9, 108):
                    a, b = rows[case], rows[case + 90]
                    require(a[0] != b[0] and a[1:3] == b[1:3], "bad comparison inputs")
                    left, right = run(isa, code, a, 0xcc, op), run(isa, code, b, 0x33, op)
                    require(left and left == right, f"{profile} trace differs")
                    print(f"{profile} case {case}: {len(left)} matching events", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=Path("build"))
    parser.add_argument("--unicorn", type=Path, default=Path("build/uc"))
    parser.add_argument("--operation", choices=("add", "sub", "mul", "pow"), default="pow")
    args = parser.parse_args()
    sys.path.insert(0, str(args.unicorn.resolve()))
    check(args.build, args.operation)
