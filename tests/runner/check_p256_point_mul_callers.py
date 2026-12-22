"""Bind the three argument producers and call target at every p256 scalar multiplication site."""
from check_arm64_artifacts import require
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_x25519_add_linked_images import macho_code_at, pe_code_at
from check_x25519_invert_linked_images import decode_call


# Offset from the checked leaf to the setup sequence, then its exact bytes.
# The final CALL/BL/JAL is decoded separately in each linked image.
SITES = {
    "arm64": [
        [-3184, "e0830091e1030091e2030291"],
        [-2876, "e0830091e1030091e2030291"],
        [-1888, "e2a30991e1a30791e0230891"],
        [-716, "e0830191e1830a91e2030391"],
        [-700, "e0030091e1030b91e2830491"],
    ],
    "x86_64": [
        [-4414, "488d7c2420488d3424488d942480000000"],
        [-4030, "488d7c2420488d3424488d942480000000"],
        [-2521, "488d942468020000488db424e8010000488dbc2408020000"],
        [-769, "488d7c2460488db424a0020000488d9424c0000000"],
        [-743, "488d3c24488db424c0020000488d942420010000"],
    ],
    "riscv64": [
        [-7332, "08108a851001"],
        [-6286, "08108a851001"],
        [-3952, "b014ac132804"],
        [-1356, "88100c159001"],
        [-1346, "0a858c051012"],
    ],
}


def validate(isa, prefix):
    for offset, expected in SITES[isa]:
        start = len(prefix) + offset
        setup = bytes.fromhex(expected)
        require(start >= 0 and prefix[start:start + len(setup)] == setup,
                f"{isa}: scalar multiplication arguments differ at leaf {offset:+d}")
        require(decode_call(isa, prefix, start + len(setup)) == len(prefix),
                f"{isa}: scalar multiplication target differs at leaf {offset:+d}")
    return len(SITES[isa])


def check(path, platform, isa, address):
    size = -SITES[isa][0][0]
    if platform == "linux":
        code = elf_executable_bytes(path, address - size, size)
    else:
        extract = pe_code_at if platform == "windows" else macho_code_at
        code = extract(path, isa, address - size, size, leaf="crypto_p256_point_mul")
    return validate(isa, code)
