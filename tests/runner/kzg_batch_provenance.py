"""Check object-to-image relocation and literal provenance for the three KZG wrappers."""
from bisect import bisect_left

from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER
from check_bls_fp_sub_linked_images import relocs_at
from check_bls_sk_to_pk_linked_images import GENERATOR, ONE, public_entry
from check_kzg_bit_reversal_linked_images import input_address, signed
from check_kzg_fr_inverse_linked_images import ONE as FR_ONE, call_target
from check_kzg_roots_of_unity_linked_images import local_addresses

TWIST_GENERATOR = bytes.fromhex(
    "100a9402a28ff2f51a96b48726fbf5b380e52a3eb593a8a1e9ae3c1a9d999498"
    "6b36631863b7676fd7bc50439291810506f6239e75c0a9a5c360cdbc9dc5a0aa"
    "067886e2187eb13b67b34185ccb61a1b478515f20eedb6c2f3ed6073092a9211"
    "4a4c4960f80a734c5a9c365e1ffa7c595a630aaa6c85e6e75f490d6ee9b5efbb"
    "a225eff075a9d307e5da807e8efd83005db064df92fcc0addc61142b0a27aa18"
    "a0ebe43b6aacad863aa33dc94e5c4979edca3ca4505817e7f21bde63a1c22b0b"
)

DOMAIN = b"RCKZGBATCH___V1_"
BLOB = "KzgVerifyBlobKzgProofBatch"
CELL = "KzgVerifyCellKzgProofBatch"
RECOVER = "KzgRecoverCellsAndKzgProofs"
SITES = {
    "arm64": {
        BLOB: [(260, 1), (296, 9), (412, 9), (592, 11), (888, 9), (948, 11), (1248, 9), (1356, 11)],
        CELL: [(532, 1), (700, 11), (1012, 0), (1024, 1), (1028, 2)],
        RECOVER: [(200, 1), (232, 0), (320, 1), (324, 2), (340, 0), (424, 11), (756, 1),
                  (764, 3), (852, 1), (860, 3), (872, 1), (880, 3), (920, 1), (928, 3),
                  (944, 1), (1032, 1), (1040, 3)],
    },
    "x86_64": {
        BLOB: [(267, 6), (473, 0), (484, 0), (714, 1), (1069, 0), (1254, 1), (1783, 0), (2137, 1)],
        CELL: [(603, 6), (827, 1), (1195, 7), (1210, 6), (1217, 2)],
        RECOVER: [(206, 6), (244, 7), (329, 6), (336, 2), (358, 7), (433, 1), (900, 6),
                  (914, 1), (1040, 6), (1057, 1), (1076, 6), (1086, 1), (1126, 6), (1136, 1),
                  (1162, 6), (1288, 6), (1298, 1)],
    },
    "riscv64": {
        BLOB: [(206, 11), (364, 6), (606, 29), (860, 5), (894, 29), (1132, 5), (1166, 29)],
        CELL: [(370, 11), (538, 29), (760, 10), (774, 11), (782, 12), (1010, 12)],
        RECOVER: [(160, 11), (192, 10), (282, 11), (290, 12), (310, 10), (386, 29), (760, 11),
                  (776, 13), (868, 11), (878, 13), (892, 11), (902, 13), (940, 11), (950, 13),
                  (974, 11), (1066, 11), (1076, 13)],
    },
}


def literals(isa, stem):
    if stem == BLOB:
        domain = {"arm64": [131240, DOMAIN], "x86_64": [DOMAIN[:8], DOMAIN[8:]], "riscv64": [DOMAIN]}
        values = [4096, *domain[isa], FR_ONE, GENERATOR, ONE, TWIST_GENERATOR, ONE]
    elif stem == CELL:
        values = [64, FR_ONE, 8192, 8192, 32] + ([64] if isa == "riscv64" else [])
    else:
        values = [64, 8192, 8192, 32, 128, FR_ONE, 8192, 0, 8192, 1, 8192, 0, 8192, 0, 8192, 8192, 1]
    for (site, reg), val in zip(SITES[isa][stem], values, strict=True):
        skip = 0 if isa == "x86_64" else 40 if val == FR_ONE else 56 if val == ONE else 0
        yield site, reg, skip, val.to_bytes(8, "little") if isinstance(val, int) else val


def pool_data(isa, stem, code, base, read):
    result = []
    for site, reg, skip, value in literals(isa, stem):
        if isa == "arm64" and stem == BLOB and site == 296:
            word = int.from_bytes(code[site:site+4], "little")
            require(word & 0xff00001f == 0x58000009, "missing challenge capacity load")
            ptr = base + site + 4 * signed(word >> 5 & 0x7ffff, 19)
        elif isa == "x86_64" and stem == BLOB and site in (473, 484):
            require(code[site:site+3] == bytes.fromhex("488b05"), "missing batch domain load")
            ptr = base + site + 7 + int.from_bytes(code[site+3:site+7], "little", signed=True)
        else:
            ptr = input_address(lambda a, n: code[a-base:a-base+n], isa, base+site, reg)
        if skip:
            if isa == "arm64":
                pos, add = site + 4, 0x91000000 | skip << 10 | reg << 5 | reg
            else:
                pos, add = site + 8, skip << 20 | reg << 15 | reg << 7 | 0x13
            require(code[pos:pos+4] == add.to_bytes(4, "little"), f"{stem} literal offset at {site}")
        require(ptr % 8 == 0 and read(ptr+skip, len(value)) == value, f"{isa} {stem} literal at {site}")
        result.append(ptr - base)
    return result


def branch_bits(kind, word):
    # Pairs are (instruction bit, displacement bit, length).
    if kind == "R_RISCV_BRANCH":
        require(word & 127 == 99, "invalid branch relocation")
        return 4, 13, [(31, 12, 1), (25, 5, 6), (8, 1, 4), (7, 11, 1)]
    if kind == "R_RISCV_RVC_BRANCH":
        require(word & 0xc003 == 0xc001, "invalid compressed branch relocation")
        return 2, 9, [(12, 8, 1), (10, 3, 2), (5, 6, 2), (3, 1, 2), (2, 5, 1)]
    require(kind == "R_RISCV_RVC_JUMP" and word & 0xe003 == 0xa001, "invalid compressed jump relocation")
    return 2, 12, [(12, 11, 1), (11, 4, 1), (9, 8, 2), (8, 10, 1), (7, 6, 1), (6, 7, 1),
                   (3, 1, 3), (2, 5, 1)]


def rv_provenance(stem, original, linked, calls, reloc, symbols, text, origin):
    # Each AUIPC/JALR pair becomes one JAL. Re-expand in descending order before
    # checking the remaining relocations against the object's section offsets.
    sites = [site for site, _, _ in calls]
    raw_sites = [site + 4*i for i, site in enumerate(sites)]
    for raw, (site, name, _) in reversed(list(zip(raw_sites, calls, strict=True))):
        require(reloc.pop((raw, "R_RISCV_CALL_PLT")) == name and
                reloc.pop((raw, "R_RISCV_RELAX")) == "*ABS*", "incorrect KZG call relaxation")
        linked[site:site+4] = bytes.fromhex("97000000e7800000")
    for site, reg, skip, value in literals("riscv64", stem):
        raw = site + 4 * bisect_left(sites, site)
        hi = reloc.pop((raw, "R_RISCV_PCREL_HI20"))
        lo = reloc.pop((raw+4, "R_RISCV_PCREL_LO12_I"))
        address = symbols[hi] + skip
        require(symbols[lo] == origin + raw and text[address:address+len(value)] == value,
                f"{stem} incorrect object literal at {site}")
        for pos in (raw, raw+4):
            require(reloc.pop((pos, "R_RISCV_RELAX")) == "*ABS*", "incorrect address relaxation")
        linked[raw:raw+4] = (reg << 7 | 0x17).to_bytes(4, "little")
        linked[raw+4:raw+8] = (reg << 15 | reg << 7 | 0x13).to_bytes(4, "little")
    for (raw, kind), symbol in reloc.items():
        dest = symbols[symbol] - origin
        require(0 <= dest < len(original), f"{stem} nonlocal branch")
        expected = dest - raw - 4*(bisect_left(raw_sites, dest) - bisect_left(raw_sites, raw))
        word = int.from_bytes(linked[raw:raw+4], "little")
        width, bits, fields = branch_bits(kind, word)
        delta, mask = 0, 0
        for src, dst, size in fields:
            chunk = (1 << size) - 1
            delta |= ((word >> src) & chunk) << dst
            mask |= chunk << src
        require(signed(delta, bits) == expected, f"{stem} incorrect branch relaxation at {raw}")
        linked[raw:raw+width] = (word & ~mask).to_bytes(4, "little")[:width]


def provenance(obj, system, isa, name, stem, code, info):
    section = "__text" if system == "macos" else ".text"
    calls = info["calls"]
    linked = bytearray(b"".join(code))
    extent = len(linked) + (4*len(calls) if isa == "riscv64" else 0)
    origin = public_entry(obj, system, "llvm-nm", extent, name)
    text = bytes(BINDER.object_text("llvm-objdump", obj, section))
    original = text[origin:origin+extent]
    symbols = local_addresses(obj, "llvm-nm")
    records = relocs_at(obj, origin, extent, section, "llvm-objdump")
    reloc = {(off, kind): target for off, kind, target in records}
    require(len(records) == len(reloc), f"{obj} duplicate relocations")
    if isa == "riscv64":
        rv_provenance(stem, original, linked, calls, reloc, symbols, text, origin)
    else:
        kinds = {("linux", "arm64"): "R_AARCH64_CALL26", ("linux", "x86_64"): "R_X86_64_PLT32",
                 ("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26", ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                 ("macos", "arm64"): "ARM64_RELOC_BRANCH26", ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}
        for site, callee, _ in calls:
            public = callee in ("crypto_sha256", "crypto_bls_g1_add", "crypto_bls_g1_neg")
            symbol = ("_" if public and system == "macos" else "") + callee
            if system == "windows" or (system == "macos" and isa == "x86_64") or \
                    (public if system == "linux" else callee == "crypto_sha256"):
                pos = site + int(isa == "x86_64")
                target = symbol + ("-0x4" if (system, isa) == ("linux", "x86_64") else "")
                require(reloc.pop((pos, kinds[system, isa])) == target, f"{obj} wrong call to {callee}")
                linked[pos:pos+4] = bytes.fromhex("00000094" if isa == "arm64" else "00000000")
            else:
                require(call_target(original, origin, site, isa) == symbols[symbol],
                        f"{obj} wrong resolved call at {site}")
        if (system, isa) == ("macos", "x86_64"):
            for (site, _, _, val), delta in zip(literals(isa, stem), info["literal_deltas"], strict=True):
                pos = site + 3
                # Mach-O resolves same-atom references locally in the final wrapper.
                anchor = reloc.pop((pos, "X86_64_RELOC_SIGNED"), None)
                if anchor is None:
                    require(stem == RECOVER and original[pos:pos+4] == linked[pos:pos+4],
                            f"{obj} missing constant relocation at {site}")
                base = origin + pos + 4 if anchor is None else symbols[anchor]
                address = base + int.from_bytes(original[pos:pos+4], "little", signed=True)
                require(address == origin+delta and text[address:address+len(val)] == val,
                        f"{obj} incorrect constant addend at {site}")
                linked[pos:pos+4] = original[pos:pos+4]
        else:
            require(pool_data(isa, stem, original, origin, lambda a,n: text[a:a+n]) == info["literal_deltas"],
                    f"{obj} pool offsets differ")
        require(not reloc, f"{obj} unexpected relocation {reloc}")
    require(linked == original, f"{obj} {stem} differs outside checked relocations")
    return {"entry": origin, "extent": extent, "relocations": len(records)}
