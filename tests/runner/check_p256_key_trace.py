#!/usr/bin/env python3
"""Compare complete P-256 public key and ECDH executions on linked core images."""
import argparse
from array import array
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_p256_mod_pow_trace import profiles, target, region, require
from check_p256_point_affine_linked_images import MODELS as AFFINE
from check_p256_point_mul_linked_images import MODELS as PRODUCT, LITERAL, literal_address
from check_p256_point_load_linked_images import TARGETS, source_bytes, elf_executable_bytes, pe_code_at, macho_code_at
from check_p256_public_key_linked_images import public_entry

ROOT = Path(__file__).resolve().parents[2]
START, STOP, DATA, TOP = 0x80000000, 0x8000f000, 0x80010000, 0x80020000


def execute(isa, image, grants, row, fill, public):
    import unicorn as uc
    arch, mode, regs, sp, lr, result, pc = target(isa)
    vm = uc.Uc(arch, mode)
    vm.mem_map(START, DATA - START, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
    vm.mem_map(DATA, TOP - DATA, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    for off, raw in image:
        vm.mem_write(START + off, raw)
    if public:
        args = [DATA, DATA + 32]
        inputs, status, want = row[:32], row[32], row[33:]
    else:
        args = [DATA, DATA + 72, DATA + 104]
        inputs, status, want = row[:65] + bytes([fill])*7 + row[65:97], row[97], row[98:]
    output = bytes([fill])*len(want)
    vm.mem_write(DATA, inputs + output)
    vm.mem_write(TOP - 4096, bytes([fill])*4096)
    for reg, ptr in zip(regs, args):
        vm.reg_write(reg, ptr)
    frame = {"x86_64": 1272, "arm64": 1312, "riscv64": 1392}[isa]
    access = grants.copy()
    def permit(ptr, size, bits):
        access[ptr - START:ptr - START + size] = bytes([bits])*size
    permit(DATA, 32 if public else 65, 1)
    if not public:
        permit(DATA + 72, 32, 1)
    permit(args[-1], len(output), 3)
    permit(TOP - frame, frame, 3)
    if lr is None:
        permit(TOP - 8, 8, 1)
        vm.mem_write(TOP - 8, STOP.to_bytes(8, "little"))
        vm.reg_write(sp, TOP - 8)
    else:
        vm.reg_write(lr, STOP)
        vm.reg_write(sp, TOP)
    events = array("Q")

    def observe(addr, width, kind, mask):
        off = addr - START
        if not (0 <= off <= len(access) - width and 0 < width < 256 and
                all(b & mask for b in access[off:off+width])):
            raise ValueError(f"undeclared access at {addr:#x} size {width} kind {kind}")
        events.append(addr | (width << 48) | (kind << 56))

    def memory(_, kind, addr, width, value, user):
        observe(addr, width, kind, 2 if kind == uc.UC_MEM_WRITE else 1)

    def step(_, addr, width, user):
        observe(addr, width, 0, 4)

    vm.hook_add(uc.UC_HOOK_CODE, step)
    vm.hook_add(uc.UC_HOOK_MEM_READ | uc.UC_HOOK_MEM_WRITE, memory)
    vm.emu_start(START, STOP, count=9000000)
    require(vm.reg_read(pc) == STOP and vm.reg_read(result) == status and vm.reg_read(sp) == TOP,
            "incorrect return")
    require(vm.mem_read(DATA, len(inputs) + len(output)) == inputs + (output if status else want),
            "incorrect output or modified inputs")
    return events


def check(build, op):
    public = op == "public-key"
    entry = "crypto_p256_public_key" if public else "crypto_p256_ecdh"
    models = {**PRODUCT, **AFFINE, entry: "P256PublicKeyImage" if public else "P256ECDHImage"}
    if not public:
        models["crypto_p256_point_load"] = "P256PointLoadImage"
    rows = [bytes(map(int, line.split())) for line in
            (build / f"verification/p256-{op}-inputs.txt").read_text().splitlines()]
    require(len(rows) == (32 if public else 380) and
            all(len(row) == (98 if public else 130) for row in rows), "incorrect reference records")
    pairs = ((0, 1), (2, 3)) if public else ((369, 375), (4, 374))
    with TemporaryDirectory() as directory:
        for isa in ("x86_64", "arm64", "riscv64"):
            expected = {}
            for fn, model in models.items():
                source = (ROOT / f"lean/Models/{model}.lean").read_text()
                if model == "Secp256k1ModPowImage":
                    source = re.sub(r"^def (?:multiplierOffset|callSites) .*\n", "", source, flags=re.M)
                expected[fn] = source_bytes(source, TARGETS[isa][0])
            for profile, system, binary in profiles(build, Path(directory), isa):
                start = public_entry(binary, system, "llvm-nm", len(expected[entry]), symbol=entry)
                image, grants = [], bytearray(TOP - START)
                for fn, code in expected.items():
                    if fn == entry:
                        addr = start
                        if system == "linux":
                            raw = elf_executable_bytes(binary, addr, len(code))
                        else:
                            read = pe_code_at if system == "windows" else macho_code_at
                            raw = read(binary, isa, addr, len(code), leaf=entry)
                    else:
                        addr, raw = region(system, binary, isa, fn, len(code), "llvm-nm")
                    require(code == raw and 0 <= addr - start < STOP - START - len(code),
                            f"{profile} wrong code for {fn}")
                    image.append((addr - start, code))
                    grants[addr-start:addr-start+len(code)] = bytes([4])*len(code)
                    if fn == "crypto_p256_point_mul":
                        table = literal_address(isa, code, addr, *LITERAL[isa])
                if system == "linux":
                    constants = elf_executable_bytes(binary, table, 336)
                else:
                    constants = read(binary, isa, table, 336, leaf=entry)
                image.append((table - start, constants))
                grants[table-start:table-start+336] = bytes([1])*336
                for a, b in pairs:
                    require(rows[a][:32] != rows[b][:32] if public else
                            rows[a][:65] == rows[b][:65] and rows[a][65:97] != rows[b][65:97],
                            "incorrect public or private inputs")
                    left = execute(isa, image, grants, rows[a], 0xcc, public)
                    right = execute(isa, image, grants, rows[b], 0x33, public)
                    require(left and left == right, f"{profile} traces differ")
                    print(f"{profile} pair {a}/{b}: {len(left)} matching events", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=Path("build"))
    parser.add_argument("--unicorn", type=Path, default=Path("build/uc"))
    parser.add_argument("--operation", choices=("public-key", "ecdh"), required=True)
    args = parser.parse_args()
    sys.path.insert(0, str(args.unicorn.resolve()))
    check(args.build, args.operation)
