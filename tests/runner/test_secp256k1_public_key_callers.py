"""Check both nested calls and the shared rejection gate against the registered image."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_secp256k1_projective_linked_images import (
    PUBLIC, PUBLIC_SITES, ROOT, SIZES, TARGETS, calls, chunks, elf_executable_bytes,
    public_entry, validate_public_image,
)


def check(build):
    source = (ROOT / "lean/Models/Secp256k1PublicKeyImage.lean").read_text()
    for isa in sorted(TARGETS):
        path = build / ("linux-" + isa) / "runner"
        size = SIZES["public_key"][isa]
        entry = public_entry(path, "linux", "llvm-nm", size, symbol=PUBLIC)
        raw = elf_executable_bytes(path, entry, size)
        validate_public_image(source, isa, raw)
        sites = calls(chunks(path, entry, raw, isa, "llvm-objdump"), entry, isa)
        if len(sites) != 2:
            raise ValueError(f"{isa}: expected two nested calls")
        mutations = [PUBLIC_SITES[isa][2]]
        for offset, _ in sites:
            mutations.extend([offset - 1, offset + (1 if isa == "x86_64" else 3)])
        for i in mutations:
            changed = bytearray(raw)
            changed[i] ^= 1
            try:
                validate_public_image(source, isa, changed)
            except ValueError:
                continue
            raise ValueError(f"{isa}: accepted mutation at {i}")
        print(f"{isa}: rejected 2 setup and 2 target mutations")


if __name__ == "__main__":
    check(Path(sys.argv[1] if len(sys.argv) > 1 else "build"))
