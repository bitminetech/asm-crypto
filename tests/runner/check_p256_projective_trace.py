#!/usr/bin/env python3
"""Replay P-256 projective calls with different input points and scratch bytes."""
import argparse
import re
from importlib import import_module
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_p256_mod_pow_trace import profiles, target, region, require
from check_p256_point_load_linked_images import constants, source_bytes, TARGETS

ROOT = Path(__file__).resolve().parents[2]


def run(isa, code, tables, row, fill, op):
    import unicorn as uc
    arch, mode, regs, sp, lr, result, pc = target(isa)
    vm = uc.Uc(arch, mode)
    start, stop, data, top = 0x80000000, 0x8000f000, 0x80010000, 0x80020000
    vm.mem_map(start, data - start, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
    vm.mem_map(data, top - data, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    for off, raw in code + tables:
        vm.mem_write(start + off, raw)
    size_out = 64 if op == "affine" else 96
    source, want = row[:-size_out], row[-size_out:]
    output = data + len(source)
    vm.mem_write(data, source + bytes([fill]) * size_out)
    vm.mem_write(top - 4096, bytes([fill]) * 4096)
    for reg, ptr in zip(regs, range(data, output + 1, 96)):
        vm.reg_write(reg, ptr)
    if lr is None:
        vm.mem_write(top - 8, stop.to_bytes(8, "little"))
        vm.reg_write(sp, top - 8)
    else:
        vm.reg_write(lr, stop)
        vm.reg_write(sp, top)
    events = []
    reserve = {"arm64": 384, "x86_64": 408, "riscv64": 432}[isa] + (160 if op == "add" else 0)
    if op == "affine":
        reserve = {"arm64": 336, "x86_64": 344, "riscv64": 400}[isa]
    low, high = top - reserve, top - (8 if lr is None else 0)

    def access(_, kind, addr, size, value, user):
        allowed = low <= addr <= high - size or output <= addr <= output + size_out - size
        if kind == uc.UC_MEM_READ:
            allowed |= (data <= addr <= output - size or high <= addr <= top - size or
                        any(start + off <= addr <= start + off + len(raw) - size for off, raw in tables))
        require(allowed, f"outside permitted data at {addr:#x}")
        events.append((kind, addr, size))

    def step(_, addr, size, user):
        require(any(start + off <= addr <= start + off + len(raw) - size for off, raw in code),
                "outside linked point and field instructions")
        events.append((0, addr, size))

    vm.hook_add(uc.UC_HOOK_CODE, step)
    vm.hook_add(uc.UC_HOOK_MEM_READ | uc.UC_HOOK_MEM_WRITE, access)
    vm.emu_start(start, stop, count=500000)
    require(vm.reg_read(pc) == stop and vm.reg_read(result) == 0 and vm.reg_read(sp) == top,
            "wrong return address, status or stack")
    require(vm.mem_read(output, size_out) == want, "incorrect projective output")
    return events


def check(build, op):
    binder = import_module(f"check_p256_point_{op}_linked_images")
    rows = [bytes(map(int, line.split())) for line in
            (build / f"verification/p256-point-{op}-inputs.txt").read_text().splitlines()]
    require(len(rows) == 260 and all(len(r) == {"double": 192, "add": 288, "affine": 160}[op] for r in rows),
            "incomplete projective reference records")
    with TemporaryDirectory() as directory:
        for isa in ("x86_64", "arm64", "riscv64"):
            module = TARGETS[isa][0]
            expected = {}
            for fn, model in binder.MODELS.items():
                source = (ROOT / f"lean/Models/{model}.lean").read_text()
                if model == "Secp256k1ModPowImage":
                    source = re.sub(r"^def (?:multiplierOffset|callSites) .*\n", "", source, flags=re.M)
                expected[fn] = source_bytes(source, module)
            text = (ROOT / f"lean/Models/P256Point{op.title()}Image.lean").read_text()
            part = text.split(f"namespace Crypto.P256.Point{op.title()}Image.{module}\n", 1)[1]
            sites = binder.definition_list(part, "literalSites")
            registers = {"x86_64": (0x3d, 0x35), "arm64": (28, 27), "riscv64": (27, 26)}[isa]
            literals = constants(ROOT)
            if op == "affine":
                registers = {"x86_64": (bytes.fromhex("4c8d3d"), bytes.fromhex("488d35")),
                             "arm64": (21, 1), "riscv64": (21, 11)}[isa]
                prime = int.from_bytes(literals[0][:32], "little")
                literals = (literals[0], (prime - 2).to_bytes(32, "little"))
                kinds = ["pow", "mul", "mul", "mul"]
            else:
                schedule = (ROOT / f"lean/Proofs/P256Point{op.title()}/ScheduleLayout.lean").read_text()
                kinds = re.findall(r"⟨\.(mul|add|sub),", schedule)
            for profile, system, binary in profiles(build, Path(directory), isa):
                code = []
                for fn, image in expected.items():
                    addr, raw = region(system, binary, isa, fn, len(image), "llvm-nm")
                    require(raw == image, f"{profile} {fn} differs")
                    if fn == binder.ENTRY:
                        entry = addr
                    code.append((addr - entry, raw))
                tables = [(binder.literal_address(isa, code[0][1], 0, off, reg), table)
                          for off, reg, table in zip(sites, registers, literals)]
                binder.inspect(binary, system, isa, "llvm-nm", expected,
                               (binder.definition_list(part, "callSites"),
                                kinds, sites), literals)
                for a, b in ((0, 2), (23, 259)):
                    require(rows[a][:-96] != rows[b][:-96], "paired points are identical")
                    left = run(isa, code, tables, rows[a], 0xcc, op)
                    right = run(isa, code, tables, rows[b], 0x33, op)
                    require(left and left == right, f"{profile} point trace differs")
                    print(f"{profile} pair {a}/{b}: {len(left)} matching events")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=Path("build"))
    parser.add_argument("--unicorn", type=Path, default=Path("build/uc"))
    parser.add_argument("--operation", choices=("double", "add", "affine"), required=True)
    args = parser.parse_args()
    sys.path.insert(0, str(args.unicorn.resolve()))
    check(args.build, args.operation)
