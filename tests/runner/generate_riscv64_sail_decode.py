#!/usr/bin/env python3
"""Generate Lean certificates for the upstream Sail RV64 decoder."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import sys
from typing import Union

ROOT = Path(__file__).resolve().parents[2]
MODELS = ROOT / "lean/Models"

HEADER = """namespace Crypto.RISCV64.SailPort
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) :
    ∀ off ∈ start :: starts, P off := by
  intro off hoff
  rcases List.mem_cons.mp hoff with rfl | hmem
  · exact h
  · exact hs off hmem

"""


def image_bytes(text):
    return bytes(int(byte, 16) for byte in re.findall(r"0x[\da-fA-F]{2}\b", text))


def rv64_namespace(source):
    return re.split(r"^namespace (?:[\w.]+\.)?RISCV64$",
                    source.read_text(encoding="utf-8"), maxsplit=1, flags=re.M)[1]


def sha_image():
    text = (MODELS / "RISCV64SHA256Image.lean").read_text(encoding="utf-8")
    code_end = int(re.search(r"def codeEnd : Nat := (0x[\da-fA-F]+)", text)[1], 16)
    image = image_bytes(re.search(r"def image : Array UInt8 := #\[(.*?)\]", text, re.S)[1])
    if code_end > len(image):
        raise ValueError("SHA-256 code extends past the end of the image")
    return image[:code_end]


def routine_image(algo, name):
    text = rv64_namespace(MODELS / f"{algo}Image.lean")
    pat = rf"def {name} : [^\n]*Routine := ⟨[^#]*#\[(.*?)\]"
    return image_bytes(re.search(pat, text, re.S)[1])


def instruction_chunks(algo, name, *, has_namespace=True, model_dir=MODELS):
    source = model_dir / f"{algo}Image.lean"
    text = rv64_namespace(source) if has_namespace else source.read_text(encoding="utf-8")
    pat = rf"def {name} : List \(Array UInt8\) := \[(.*?)^\]"
    return tuple(image_bytes(chunk) for chunk in re.findall(
        r"#\[(.*?)\]", re.search(pat, text, re.M | re.S)[1], re.S
    ))


def instructions(image):
    offset = 0
    while offset < len(image):
        low = image[offset]
        width = 4 if low & 3 == 3 else 2
        if width == 4 and low & 31 == 31:
            raise ValueError(f"Unsupported instruction width at offset {offset:#x}")
        if offset + width > len(image):
            raise ValueError(f"Incomplete instruction at offset {offset:#x}")
        word = int.from_bytes(image[offset:offset + width], "little")
        yield offset, width, word
        offset += width


@dataclass(frozen=True)
class Image:
    name: str
    imports: tuple
    data: Union[bytes, tuple[bytes, ...]]
    relation: str
    legacy_decode: str
    project: str
    starts: str
    indexed: bool = False
    batch_size: int = 75

    @property
    def module(self):
        return f"Sail{self.name}Decode"

    def instructions(self):
        if not self.indexed:
            yield from instructions(self.data)
            return
        for idx, chunk in enumerate(self.data):
            words = list(instructions(chunk))
            if len(words) != 1:
                raise ValueError(f"{self.name} chunk {idx} is not one instruction")
            _, width, word = words[0]
            yield idx, width, word


CHUNK_GROUPS = {
    "keccak256": ("Keccak256", "keccak", ("instructions",)),
    "chacha20": ("ChaCha20", "chacha", ("blockInstructions", "xorInstructions")),
    "poly1305": ("Poly1305", "poly", (
        "encryptInstructions", "decryptInstructions", "macInstructions",
        "initInstructions", "blocksInstructions", "emitInstructions",
    )),
    "aes128-ctr": ("AES128CTR", "aes", (
        "ctrInstructions", "expandInstructions", "ctrXorInstructions", "encrypt4Instructions",
        "bitsliceInstructions", "sboxInstructions", "mixInstructions",
    )),
}
FP2_COMPAT = {
    "bls-fp2-add-compat": "BlsFp2AddCompat",
    "bls-fp2-sub-compat": "BlsFp2SubCompat",
    "bls-fp2-mul-nr-compat": "BlsFp2MulNrCompat",
}

IMAGE_GROUPS = (
    *FP2_COMPAT,
    "kzg-challenge-qualified", "kzg-cell-challenge", "bls-xmd", "kzg-fr-add",
    "kzg-fr-sub",
    "kzg-fr-mul",
    "kzg-fr-neg",
    "kzg-fr-canonical",
    "kzg-fr-to-bytes",
    "kzg-fr-from-bytes",
    "kzg-fr-from-u64",
    "kzg-fr-from-digest",
    "kzg-fr-pow",
    "kzg-fr-inverse-qualified",
    "kzg-roots-of-unity-qualified",
    "kzg-bit-reversal",
    "kzg-coset-fft", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells", "kzg-compute-cells-and-kzg-proofs", "kzg-extended-cells", "kzg-interpolate", "kzg-eval-to-coeff", "kzg-domain-qualified", "kzg-cell-indices", "kzg-shift-vals", "kzg-blob-to-poly",
    "bls-fp-pow-standard",
    "secp256k1-mod-sub", "ed25519-scalar-add", "ed25519-fe-mul", "ed25519-public-key-abi", "ed25519-sign-entry", "ed25519-verify-entry", "ed25519-verify-decoder-power",
    "bls-fp-from-bytes-standard", "bls-fp-add-standard", "bls-fp-sub-standard", "bls-fp-mul-standard", "bls-fp-neg-standard", "bls-fp2-neg-legacy", "bls-fp2-neg", "bls-fp2-add-standard", "bls-fp2-sub-standard", "bls-fp2-mul-nr-standard", "bls-fp2-mul-fp-standard", "bls-fp6-add-standard", "bls-fp6-sub-standard", "bls-fp6-mul-v-standard", "sha256", "hmac-sha256", "hkdf-sha256", "p256-mod-mul", "bls-g1-double", "bls-g1-double-standard", "bls-g1-add", "bls-g1-decode", "bls-g2-decode", "bls-miller-double", "bls-miller-add", "bls-miller-loop", "bls-pairing-check", "bls-core-verify-point", "bls-core-verify", "bls-verify", "kzg-batch-wrappers", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-fast-verify", "bls-aggregate", "bls-key-validate-point", "bls-key-validate", "kzg-validate-g1", "bls-g1-in-subgroup", "bls-g2-double", "bls-g2-add", "bls-g2-neg",
    "aes128-gcm-ae", "aes128-gcm-ad", "bls-secret-key", "bls-g1-add-affine", "ed25519-scalar-mul", "ed25519-fe-pow", "ed25519-point-encode", "ed25519-point-double", "ed25519-point-add", "ed25519-point-mul", "ed25519-point-decode", "ed25519-hash", "bls-fp-inverse", "bls-fp-inverse-standard", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-psi2", "bls-psi", "bls-fp6-inverse", "bls-iso-map-g2", "bls-swu-g", "bls-simple-swu", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-fp6-mul-standard", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-final-exponentiation", "bls-fp12-mul-line-standard", "bls-fp12-cyclotomic-square-standard", "bls-fp12-inverse", "bls-fp12-square", "bls-fp12-mul-standard",
    "ed25519-scalar-reduce", "p256-point-load", "secp256k1-point-affine", "secp256k1-lift-x", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "p256-point-add", "p256-point-double", "p256-point-affine", "p256-point-mul", "secp256k1-public-key", "secp256k1-decompress", "secp256k1-ecdh", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify", "p256-public-key", "p256-ecdh", "bls-g1-affine", "bls-g1-compress", "kzg-batch-inverse", "kzg-quotient-in-domain", "kzg-proof-impl", "kzg-evaluate", "kzg-fft", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-fk20", "kzg-g1-fft", "kzg-g1-lincomb", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-g2-uncompress", "bls-g2-compress", "bls-g2-affine", *CHUNK_GROUPS,
)


def images(family):
    if family in FP2_COMPAT:
        name = FP2_COMPAT[family]
        chunks = f"Crypto.{name}.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image(name, (f"Models.{name}Image", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks(name, "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-xmd":
        source = (MODELS / "BlsXmdProfiles.lean").read_text(encoding="utf-8")
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        for mode, field in (("probe", "instructions"), ("runner", "instructions"), ("outer", "publicInstructions")):
            profile = mode if mode != "outer" else "probe"
            section = source.split(f"def linux_riscv64_{profile} : Linked where", 1)[1]
            code = image_bytes(section.split(f"{field} := #[", 1)[1].split("]", 1)[0])
            data = tuple(code[off:off + width] for off, width, _ in instructions(code))
            chunks = f"Crypto.BlsXmd.RISCV64.{mode}Instructions"
            yield Image(f"BlsXmd{mode.title()}",
                        ("Models.BlsXmdRVChunks", "Models.RISCV64SailDecodePoly"), data,
                        f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                        f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                        f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "kzg-cell-challenge":
        source = (MODELS / "KzgCellChallengeProfiles.lean").read_text(encoding="utf-8")
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        for mode in ("probe", "runner"):
            section = source.split(f"def linux_riscv64_{mode} : Linked where", 1)[1]
            code = image_bytes(section.split("instructions := #[", 1)[1].split("]", 1)[0])[64:]
            data = tuple(code[off:off + width] for off, width, _ in instructions(code))
            chunks = f"Crypto.Kzg.CellChallenge.RISCV64.{mode}Instructions"
            yield Image(f"KzgCellChallenge{mode.title()}",
                        ("Models.KzgCellChallengeRVChunks", "Models.RISCV64SailDecodePoly"), data,
                        f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                        f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                        f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "kzg-challenge-qualified":
        source = (MODELS / "KzgChallengeProfiles.lean").read_text(encoding="utf-8")
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        for mode in ("probe", "runner"):
            section = source.split(f"def linux_riscv64_{mode} : Linked where", 1)[1]
            code = image_bytes(section.split("instructions := #[", 1)[1].split("]", 1)[0])
            data = tuple(code[off:off + width] for off, width, _ in instructions(code))
            chunks = f"Crypto.Kzg.Challenge.RISCV64.{mode}Instructions"
            yield Image(f"KzgChallenge{mode.title()}",
                        ("Models.KzgChallengeRVChunks", "Models.RISCV64SailDecodePoly"), data,
                        f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                        f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                        f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-fp-pow-standard":
        chunks = "Crypto.BlsFpPow.Standard.riscvInstructions"
        legacy = "Crypto.BlsFpPow.RISCV64.Standard.decodeChunk"
        project = "Crypto.BlsFpPow.RISCV64.project"
        yield Image("BlsFpPowStandard", ("Models.BlsFpPowStandardImage", "Proofs.BlsFpPow.RISCVStandardCode"),
                    instruction_chunks("BlsFpPowStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {project} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", project,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "ed25519-fe-mul":
        chunks = "Crypto.Ed25519.FeMul.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Ed25519FeMul", ("Models.RISCV64SailDecodePoly", "Models.Ed25519FeMulImage"),
                    instruction_chunks("Ed25519FeMul", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "secp256k1-mod-sub":
        chunks = "Crypto.Secp256k1.ModSub.RISCV64.instructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("Secp256k1ModSub", ("Models.RISCV64SailDecodeAES", "Models.Secp256k1ModSubImage"),
                    instruction_chunks("Secp256k1ModSub", "instructions"),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "aesInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=22)
        return
    if family == "ed25519-scalar-add":
        chunks = "Crypto.Ed25519.ScalarAdd.RISCV64.instructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("Ed25519ScalarAdd", ("Models.RISCV64SailDecodeAES", "Models.Ed25519ScalarAddImage"),
                    instruction_chunks("Ed25519ScalarAdd", "instructions"),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "aesInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=22)
        return
    if family == "bls-g1-double-standard":
        chunks = "Crypto.BlsG1Double.StandardImage.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG1DoubleStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsG1DoubleStandardImage"),
                    instruction_chunks("BlsG1DoubleStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-fp-neg-standard":
        chunks = "Crypto.BlsFpNeg.StandardImage.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFpNegStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFpNegStandardImage"),
                    instruction_chunks("BlsFpNegStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=24)
        return
    if family == "bls-fp2-neg-legacy":
        chunks = "Crypto.BlsFp2NegLegacy.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp2NegLegacy", ("Models.RISCV64SailDecodeAES", "Models.BlsFp2NegLegacyImage"),
                    instruction_chunks("BlsFp2NegLegacy", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-fp2-neg":
        chunks = "Crypto.BlsFp2NegStandard.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp2NegStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFp2NegStandardImage"),
                    instruction_chunks("BlsFp2NegStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-fp6-add-standard":
        chunks = "Crypto.BlsFp6AddStandard.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp6AddStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFp6AddStandardImage"),
                    instruction_chunks("BlsFp6AddStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-fp6-sub-standard":
        chunks = "Crypto.BlsFp6SubStandard.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp6SubStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFp6SubStandardImage"),
                    instruction_chunks("BlsFp6SubStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-fp2-sub-standard":
        chunks = "Crypto.BlsFp2SubStandard.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp2SubStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFp2SubStandardImage"),
                    instruction_chunks("BlsFp2SubStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-fp2-mul-nr-standard":
        chunks = "Crypto.BlsFp2MulNrStandard.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp2MulNrStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFp2MulNrStandardImage"),
                    instruction_chunks("BlsFp2MulNrStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-fp-sub-standard":
        chunks = "Crypto.BlsFpSub.StandardImage.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFpSubStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFpSubStandardImage"),
                    instruction_chunks("BlsFpSubStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-fp-from-bytes-standard":
        chunks = "Crypto.BlsFpFromBytes.Standard.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("BlsFpFromBytesStandard", ("Models.BlsFpFromBytesStandardImage", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("BlsFpFromBytesStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-fp-mul-standard":
        chunks = "Crypto.BlsFpMul.Standard.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("BlsFpMulStandard", ("Models.BlsFpMulStandardImage", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("BlsFpMulStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "sha256":
        yield Image("SHA256", ("Models.RISCV64SailDecodeProof",), sha_image(),
                    "SHAImageDecodeAt", "decodeAt", "shaInstruction",
                    "shaInstructionStarts")
        return
    if family == "bls-fp-add-standard":
        chunks = "Crypto.BlsFpAdd.StandardImage.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFpAddStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFpAddStandardImage"),
                    instruction_chunks("BlsFpAddStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-g1-double":
        chunks = "Crypto.BlsG1Double.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG1Double", ("Models.RISCV64SailDecodeAES", "Models.BlsG1DoubleImage",),
                    instruction_chunks("BlsG1Double", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-g1-add":
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        for name, declaration in (("BlsG1Add", "riscvInstructions"),
                                  ("BlsG1AddSelect", "riscvSelectInstructions")):
            chunks = f"Crypto.BlsG1Add.{declaration}"
            yield Image(name, ("Models.RISCV64SailDecodeAES", "Models.BlsG1AddImage"),
                        instruction_chunks("BlsG1Add", declaration, has_namespace=False),
                        f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                        f"(fun idx => {legacy} {chunks}[idx]!)",
                        "aesInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-g2-neg":
        chunks = "Crypto.BlsG2Neg.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("BlsG2Neg", ("Models.RISCV64SailDecodePoly", "Models.BlsG2NegImage",),
                    instruction_chunks("BlsG2Neg", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-g1-decode":
        chunks = "Crypto.BlsG1Decode.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG1Decode", ("Models.RISCV64SailDecodeAES", "Models.BlsG1DecodeImage"),
                    instruction_chunks("BlsG1Decode", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family in ("bls-miller-double", "bls-miller-add", "bls-aggregate"):
        name = "BlsAggregate" if family == "bls-aggregate" else "BlsMiller" + family.split("-")[-1].title()
        chunks = f"Crypto.{name}.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image(name, ("Models.RISCV64SailDecodeAES", f"Models.{name}Image"),
                    instruction_chunks(name, "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-g2-decode":
        chunks = "Crypto.BlsG2Decode.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG2Decode", ("Models.RISCV64SailDecodeAES", "Models.BlsG2DecodeImage"),
                    instruction_chunks("BlsG2Decode", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-key-validate-point":
        chunks = "Crypto.BlsKeyValidatePoint.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsKeyValidatePoint", ("Models.RISCV64SailDecodeAES", "Models.BlsKeyValidatePointImage"),
                    instruction_chunks("BlsKeyValidatePoint", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-key-validate":
        chunks = "Crypto.BlsKeyValidate.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsKeyValidate", ("Models.RISCV64SailDecodeAES", "Models.BlsKeyValidateImage"),
                    instruction_chunks("BlsKeyValidate", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "kzg-cell-indices":
        chunks = "Crypto.KzgCellIndices.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("KzgCellIndicesWrapped",
                    ("Models.KzgCellIndicesImage", "Proofs.RISCV64.SailOperandProof"),
                    instruction_chunks("KzgCellIndices", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "kzg-validate-g1":
        chunks = "Crypto.KzgValidateG1.Image.riscvInstructions"
        legacy = "Crypto.KzgValidateG1.RISCV64.decodeChunk"
        yield Image("KzgValidateG1", ("Models.KzgValidateG1SailDecode", "Models.KzgValidateG1Image"),
                    instruction_chunks("KzgValidateG1", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.KzgValidateG1.RISCV64.sailOperation", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-g1-in-subgroup":
        chunks = "Crypto.BlsG1InSubgroup.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG1InSubgroup", ("Models.RISCV64SailDecodeAES", "Models.BlsG1InSubgroupImage"),
                    instruction_chunks("BlsG1InSubgroup", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-g2-double":
        chunks = "Crypto.BlsG2Double.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG2Double", ("Models.RISCV64SailDecodeAES", "Models.BlsG2DoubleImage",),
                    instruction_chunks("BlsG2Double", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-g2-add":
        chunks = "Crypto.BlsG2Add.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG2Add", ("Models.RISCV64SailDecodeAES", "Models.BlsG2AddImage",),
                    instruction_chunks("BlsG2Add", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=60)
        return
    if family in ("aes128-gcm-ae", "aes128-gcm-ad"):
        name = "AES128GCMAE" if family == "aes128-gcm-ae" else "AES128GCMAD"
        chunks = f"Crypto.{name}.RISCV64.instructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image(name, ("Models.RISCV64SailDecodeAES", f"Models.{name}Image"),
                    instruction_chunks(name, "instructions"),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=24)
        return
    if family == "bls-secret-key":
        chunks = "Crypto.BlsSecretKey.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("BlsSecretKey", ("Models.RISCV64SailDecodePoly", "Models.BlsSecretKeyImage"),
                    instruction_chunks("BlsSecretKey", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=26)
        return
    if family == "bls-g1-add-affine":
        chunks = "Crypto.BlsG1AddAffine.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG1AddAffine", ("Models.RISCV64SailDecodeAES", "Models.BlsG1AddAffineImage"),
                    instruction_chunks("BlsG1AddAffine", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-fp-inverse":
        data = instruction_chunks("BlsFpInverse", "riscvInstructions", has_namespace=False)
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        for name, declaration, words in (
            ("BlsFpInversePrelude", "preludeImage", data[:20]),
            ("BlsFpInverseTail", "tailImage", data[21:]),
        ):
            chunks = f"Crypto.BlsFpInverse.RISCV64.{declaration}"
            yield Image(name, ("Models.RISCV64SailDecodePoly", "Proofs.BlsFpInverse.RISCVImageParts"), words,
                        f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                        f"(fun idx => {legacy} {chunks}[idx]!)",
                        "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-fp-inverse-standard":
        data = instruction_chunks("BlsFpInverseStandard", "riscvInstructions", has_namespace=False)
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        for name, declaration, words in (
            ("BlsFpInverseStandardPrelude", "preludeImage", data[:20]),
            ("BlsFpInverseStandardTail", "tailImage", data[21:]),
        ):
            chunks = f"Crypto.BlsFpInverse.RISCV64.Standard.{declaration}"
            yield Image(name, ("Models.RISCV64SailDecodePoly", "Proofs.BlsFpInverse.RISCVStandardImageParts"), words,
                        f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                        f"(fun idx => {legacy} {chunks}[idx]!)",
                        "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-fp2-inverse":
        chunks = "Crypto.BlsFp2Inverse.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp2Inverse", ("Models.RISCV64SailDecodeAES", "Models.BlsFp2InverseImage"),
                    instruction_chunks("BlsFp2Inverse", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-fp6-inverse":
        chunks = "Crypto.BlsFp6Inverse.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp6Inverse", ("Models.RISCV64SailDecodeAES", "Models.BlsFp6InverseImage"),
                    instruction_chunks("BlsFp6Inverse", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-iso-map-g2":
        chunks = "Crypto.BlsIsoMapG2.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsIsoMapG2", ("Models.RISCV64SailDecodeAES", "Models.BlsIsoMapG2Image"),
                    instruction_chunks("BlsIsoMapG2", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-swu-g":
        chunks = "Crypto.BlsSwuG.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsSwuG", ("Models.RISCV64SailDecodeAES", "Models.BlsSwuGImage"),
                    instruction_chunks("BlsSwuG", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-sign":
        chunks = "Crypto.BlsSign.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsSign", ("Models.RISCV64SailDecodeAES", "Models.BlsSignImage"),
                    instruction_chunks("BlsSign", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-hash-to-g2":
        chunks = "Crypto.BlsHashToG2.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsHashToG2", ("Models.RISCV64SailDecodeAES", "Models.BlsHashToG2Image"),
                    instruction_chunks("BlsHashToG2", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-hash-to-g2-point":
        chunks = "Crypto.BlsIsoMapG2.riscvPointParentInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsHashToG2Point", ("Models.RISCV64SailDecodeAES", "Models.BlsIsoMapG2Image"),
                    instruction_chunks("BlsIsoMapG2", "riscvPointParentInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-simple-swu":
        chunks = "Crypto.BlsSwuG.riscvSwuParentInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsSimpleSwu", ("Models.RISCV64SailDecodeAES", "Models.BlsSwuGImage"),
                    instruction_chunks("BlsSwuG", "riscvSwuParentInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-fp6-mul-standard":
        chunks = "Crypto.BlsFp6MulStandard.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp6MulStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFp6MulStandardImage"),
                    instruction_chunks("BlsFp6MulStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-fast-verify":
        chunks = "Crypto.BlsFastVerify.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFastVerify", ("Models.BlsFastVerifyImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("BlsFastVerify", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "kzg-batch-wrappers":
        for stem in ("KzgVerifyBlobKzgProofBatch", "KzgVerifyCellKzgProofBatch", "KzgRecoverCellsAndKzgProofs"):
            chunks = f"Crypto.{stem}.Image.riscvInstructions"
            legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
            yield Image(stem, (f"Models.{stem}Image", "Models.RISCV64SailDecodeAES"),
                        instruction_chunks(stem, "riscvInstructions", has_namespace=False),
                        f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                        f"(fun idx => {legacy} {chunks}[idx]!)",
                        "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "kzg-verify-blob-kzg-proof":
        chunks = "Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("KzgVerifyBlobKzgProof", ("Models.KzgVerifyBlobKzgProofImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("KzgVerifyBlobKzgProof", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "kzg-verify-kzg-proof":
        chunks = "Crypto.KzgVerifyKzgProof.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("KzgVerifyKzgProof", ("Models.KzgVerifyKzgProofImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("KzgVerifyKzgProof", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "kzg-verify-impl":
        chunks = "Crypto.KzgVerifyImpl.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("KzgVerifyImpl", ("Models.KzgVerifyImplImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("KzgVerifyImpl", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "kzg-trusted-setup-of-bytes":
        chunks = "Crypto.KzgTrustedSetupOfBytes.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("KzgTrustedSetupOfBytes", ("Models.KzgTrustedSetupOfBytesImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("KzgTrustedSetupOfBytes", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-eth-fast-aggregate-verify":
        chunks = "Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsEthFastAggregateVerify", ("Models.BlsEthFastAggregateVerifyImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("BlsEthFastAggregateVerify", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-fast-aggregate-verify-cached":
        chunks = "Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFastAggregateVerifyCached", ("Models.BlsFastAggregateVerifyCachedImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("BlsFastAggregateVerifyCached", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-fast-aggregate-verify":
        chunks = "Crypto.BlsFastAggregateVerify.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFastAggregateVerify", ("Models.BlsFastAggregateVerifyImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("BlsFastAggregateVerify", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-verify":
        chunks = "Crypto.BlsVerify.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsVerify", ("Models.BlsVerifyImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("BlsVerify", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-core-verify":
        chunks = "Crypto.BlsCoreVerify.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsCoreVerify", ("Models.BlsCoreVerifyImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("BlsCoreVerify", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-core-verify-point":
        chunks = "Crypto.BlsCoreVerifyPoint.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsCoreVerifyPoint", ("Models.BlsCoreVerifyPointImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("BlsCoreVerifyPoint", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-pairing-check":
        chunks = "Crypto.BlsPairingCheck.Image.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsPairingCheck", ("Models.BlsPairingCheckImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("BlsPairingCheck", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-miller-loop":
        chunks = "Crypto.BlsMillerLoop.Image.riscvInstructions"
        legacy = "Crypto.BlsMillerLoop.RISCV64.decodeChunk"
        yield Image("BlsMillerLoop", ("Models.BlsMillerLoopImage", "Proofs.BlsMillerLoop.RISCVCode"),
                    instruction_chunks("BlsMillerLoop", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-fp12-cyclotomic-pow":
        chunks = "Crypto.BlsFp12CyclotomicPow.riscvInstructions"
        legacy = "Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk"
        yield Image("BlsFp12CyclotomicPow", ("Models.BlsFp12CyclotomicPowImage", "Proofs.BlsFp12CyclotomicPow.RISCVCode"),
                    instruction_chunks("BlsFp12CyclotomicPow", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=13)
        return
    if family == "bls-fp12-frobenius":
        chunks = "Crypto.BlsFp12Frobenius.riscvInstructions"
        legacy = "Crypto.BlsFp12Frobenius.RISCV64.decodeChunk"
        yield Image("BlsFp12Frobenius", ("Models.BlsFp12FrobeniusImage", "Proofs.BlsFp12Frobenius.RISCVProjection"),
                    instruction_chunks("BlsFp12Frobenius", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt frobeniusInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "frobeniusInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "bls-final-exponentiation":
        chunks = "Crypto.BlsFinalExponentiation.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFinalExponentiation", ("Models.RISCV64SailDecodeAES", "Models.BlsFinalExponentiationImage"),
                    instruction_chunks("BlsFinalExponentiation", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-fp12-mul-line-standard":
        chunks = "Crypto.BlsFp12MulLineStandard.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp12MulLineStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFp12MulLineStandardImage"),
                    instruction_chunks("BlsFp12MulLineStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-fp12-cyclotomic-square-standard":
        chunks = "Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp12CyclotomicSquareStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFp12CyclotomicSquareStandardImage"),
                    instruction_chunks("BlsFp12CyclotomicSquareStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-g2-affine":
        chunks = "Crypto.BlsG2Affine.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG2Affine", ("Models.RISCV64SailDecodeAES", "Models.BlsG2AffineImage"),
                    instruction_chunks("BlsG2Affine", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-g1-affine":
        chunks = "Crypto.BlsG1Affine.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG1Affine", ("Models.RISCV64SailDecodeAES", "Models.BlsG1AffineImage"),
                    instruction_chunks("BlsG1Affine", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-g1-compress":
        chunks = "Crypto.BlsG1Compress.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG1Compress", ("Models.RISCV64SailDecodeAES", "Models.BlsG1CompressImage"),
                    instruction_chunks("BlsG1Compress", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-g2-uncompress":
        chunks = "Crypto.BlsG2Uncompress.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG2Uncompress", ("Models.RISCV64SailDecodeAES", "Models.BlsG2UncompressImage"),
                    instruction_chunks("BlsG2Uncompress", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-g2-compress":
        chunks = "Crypto.BlsG2Compress.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsG2Compress", ("Models.RISCV64SailDecodeAES", "Models.BlsG2CompressImage"),
                    instruction_chunks("BlsG2Compress", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-fp12-inverse":
        chunks = "Crypto.BlsFp12Inverse.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp12Inverse", ("Models.RISCV64SailDecodeAES", "Models.BlsFp12InverseImage"),
                    instruction_chunks("BlsFp12Inverse", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-fp12-square":
        chunks = "Crypto.BlsFp12Square.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp12Square", ("Models.RISCV64SailDecodeAES", "Models.BlsFp12SquareImage"),
                    instruction_chunks("BlsFp12Square", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-fp12-mul-standard":
        chunks = "Crypto.BlsFp12MulStandard.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp12MulStandard", ("Models.RISCV64SailDecodeAES", "Models.BlsFp12MulStandardImage"),
                    instruction_chunks("BlsFp12MulStandard", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-fp2-sqrt":
        chunks = "Crypto.BlsFp2Sqrt.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsFp2Sqrt", ("Models.RISCV64SailDecodeAES", "Models.BlsFp2SqrtImage"),
                    instruction_chunks("BlsFp2Sqrt", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-psi2":
        chunks = "Crypto.BlsPsi2.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsPsi2", ("Models.RISCV64SailDecodeAES", "Models.BlsPsi2Image"),
                    instruction_chunks("BlsPsi2", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "bls-psi":
        chunks = "Crypto.BlsPsi.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("BlsPsi", ("Models.RISCV64SailDecodeAES", "Models.BlsPsiImage"),
                    instruction_chunks("BlsPsi", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "p256-mod-mul":
        chunks = "Crypto.P256.ModMul.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("P256ModMul", ("Models.RISCV64SailDecodePoly", "Models.P256ModMulImage"),
                    instruction_chunks("P256ModMul", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "ed25519-scalar-mul":
        chunks = "Crypto.Ed25519.ScalarMulImage.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Ed25519ScalarMul", ("Models.RISCV64SailDecodePoly", "Models.Ed25519ScalarMulImage"),
                    instruction_chunks("Ed25519ScalarMul", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "ed25519-point-encode":
        chunks = "Crypto.Ed25519.PointEncode.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Ed25519PointEncode", ("Models.RISCV64SailDecodePoly", "Models.Ed25519PointEncodeImage"),
                    instruction_chunks("Ed25519PointEncode", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "ed25519-point-double":
        chunks = "Crypto.Ed25519.PointDouble.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Ed25519PointDouble", ("Models.RISCV64SailDecodePoly", "Models.Ed25519PointDoubleImage"),
                    instruction_chunks("Ed25519PointDouble", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "ed25519-point-add":
        chunks = "Crypto.Ed25519.PointAdd.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Ed25519PointAdd", ("Models.RISCV64SailDecodePoly", "Models.Ed25519PointAddImage"),
                    instruction_chunks("Ed25519PointAdd", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "ed25519-public-key-abi":
        chunks = "Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Ed25519PublicKeyABI", ("Models.RISCV64SailDecodePoly",
                    "Models.Ed25519PublicKeyEntryImage"),
                    instruction_chunks("Ed25519PublicKeyEntry", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=14)
        return
    if family == "ed25519-sign-entry":
        chunks = "Crypto.Ed25519.Sign.RISCV64.image"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Ed25519SignEntry", ("Models.RISCV64SailDecodePoly", "Proofs.Ed25519Sign.RISCV64Image"),
                    instruction_chunks("RISCV64", "image", model_dir=MODELS.parent / "Proofs/Ed25519Sign"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=18)
        return
    if family == "ed25519-verify-entry":
        chunks = "Crypto.Ed25519.Verify.RISCV64.image"
        native = "Crypto.Ed25519.PublicKey.RISCV64"
        yield Image("Ed25519VerifyEntry", ("Proofs.Ed25519PublicKey.RISCV64NativeCode",
                    "Proofs.Ed25519Verify.RISCV64Image"),
                    instruction_chunks("RISCV64", "image", model_dir=MODELS.parent / "Proofs/Ed25519Verify"),
                    f"(ChunkImageDecodeAt {native}.nativeInstruction {native}.decodeNative {chunks})",
                    f"(fun idx => {native}.decodeNative {chunks}[idx]!)",
                    f"{native}.nativeInstruction", f"some (List.range {chunks}.length)",
                    indexed=True, batch_size=18)
        return
    if family == "ed25519-point-mul":
        chunks = "Crypto.Ed25519.PointMul.RISCV64.instructions"
        native = "Crypto.Ed25519.PublicKey.RISCV64"
        yield Image("Ed25519PointMul", ("Proofs.Ed25519PublicKey.RISCV64NativeCode",
                    "Models.Ed25519PointMulImage"),
                    instruction_chunks("Ed25519PointMul", "instructions"),
                    f"(ChunkImageDecodeAt {native}.nativeInstruction {native}.decodeNative {chunks})",
                    f"(fun idx => {native}.decodeNative {chunks}[idx]!)",
                    f"{native}.nativeInstruction", f"some (List.range {chunks}.length)",
                    indexed=True, batch_size=18)
        return
    if family == "ed25519-hash":
        chunks = "Crypto.Ed25519.Hash.RISCV64.unixImage"
        native = "Crypto.Ed25519.PublicKey.RISCV64"
        yield Image("Ed25519Hash", ("Proofs.Ed25519PublicKey.RISCV64NativeCode",
                    "Proofs.Ed25519Hash.RISCV64Image"),
                    instruction_chunks("RISCV64", "unixImage", model_dir=MODELS.parent / "Proofs/Ed25519Hash"),
                    f"(ChunkImageDecodeAt {native}.nativeInstruction {native}.decodeNative {chunks})",
                    f"(fun idx => {native}.decodeNative {chunks}[idx]!)",
                    f"{native}.nativeInstruction", f"some (List.range {chunks}.length)",
                    indexed=True, batch_size=18)
        return
    if family == "ed25519-point-decode":
        chunks = "Crypto.Ed25519.PointDecode.RISCV64.instructions"
        native = "Crypto.Ed25519.PublicKey.RISCV64"
        yield Image("Ed25519PointDecode", ("Proofs.Ed25519PublicKey.RISCV64NativeCode",
                    "Models.Ed25519PointDecodeImage"),
                    instruction_chunks("Ed25519PointDecode", "instructions"),
                    f"(ChunkImageDecodeAt {native}.nativeInstruction {native}.decodeNative {chunks})",
                    f"(fun idx => {native}.decodeNative {chunks}[idx]!)",
                    f"{native}.nativeInstruction", f"some (List.range {chunks}.length)",
                    indexed=True, batch_size=18)
        return
    if family == "ed25519-verify-decoder-power":
        chunks = "Crypto.Ed25519.FePow.RISCV64.instructions"
        native = "Crypto.Ed25519.PublicKey.RISCV64"
        yield Image("Ed25519VerifyDecoderPower", ("Proofs.Ed25519PublicKey.RISCV64NativeCode",
                    "Models.Ed25519FePowImage"),
                    instruction_chunks("Ed25519FePow", "instructions"),
                    f"(ChunkImageDecodeAt {native}.nativeInstruction {native}.decodeNative {chunks})",
                    f"(fun idx => {native}.decodeNative {chunks}[idx]!)",
                    f"{native}.nativeInstruction", f"some (List.range {chunks}.length)",
                    indexed=True, batch_size=18)
        return
    if family == "ed25519-fe-pow":
        chunks = "Crypto.Ed25519.FePow.RISCV64.instructions"
        data = instruction_chunks("Ed25519FePow", "instructions")
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        windows = (
            ("Entry", 0, 30, f"({chunks}.take 30)"),
            ("SquareCall", 30, 34, f"(({chunks}.drop 30).take 4)"),
            ("ProductCall", 41, 45, f"(({chunks}.drop 41).take 4)"),
            ("SquareCopy", 46, 54, f"(({chunks}.drop 46).take 8)"),
            ("Output", 56, 64, f"(({chunks}.drop 56).take 8)"),
            ("Status", 64, 65, f"(({chunks}.drop 64).take 1)"),
            ("Return", 65, len(data), f"({chunks}.drop 65)"),
        )
        for name, start, end, window in windows:
            yield Image(
                f"Ed25519FePow{name}", ("Models.RISCV64SailDecodePoly", "Models.Ed25519FePowImage"),
                data[start:end], f"(ChunkImageDecodeAt polyInstruction {legacy} {window})",
                f"(fun idx => {legacy} {window}[idx]!)", "polyInstruction",
                f"some (List.range {window}.length)", indexed=True,
            )
        native = "Crypto.Ed25519.PublicKey.RISCV64"
        for name, start, count in (("Probe", 34, 7), ("Latch", 54, 2)):
            window = f"(({chunks}.drop {start}).take {count})"
            yield Image(
                f"Ed25519FePow{name}", ("Proofs.Ed25519FePow.RISCV64Code",),
                data[start:start + count],
                f"(ChunkImageDecodeAt {native}.nativeInstruction {native}.decodeNative {window})",
                f"(fun idx => {native}.decodeNative {window}[idx]!)",
                f"{native}.nativeInstruction", f"some (List.range {window}.length)", indexed=True,
            )
        namespace = "Crypto.Ed25519.FePow.RISCV64"
        window = f"(({chunks}.drop 45).take 1)"
        yield Image(
            "Ed25519FePowJoin", ("Proofs.Ed25519FePow.RISCV64Code",),
            data[45:46], f"(ChunkImageDecodeAt {namespace}.joinInstruction {namespace}.decodeJoin {window})",
            f"(fun idx => {namespace}.decodeJoin {window}[idx]!)",
            f"{namespace}.joinInstruction", f"some (List.range {window}.length)", indexed=True,
        )
        return
    if family == "ed25519-scalar-reduce":
        chunks = "Crypto.Ed25519.ScalarReduceImage.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Ed25519ScalarReduce", ("Models.RISCV64SailDecodePoly", "Models.Ed25519ScalarReduceImage"),
                    instruction_chunks("Ed25519ScalarReduce", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "p256-point-load":
        chunks = "Crypto.P256.PointLoadImage.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("P256PointLoad", ("Models.RISCV64SailDecodePoly", "Models.P256PointLoadImage"),
                    instruction_chunks("P256PointLoad", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "secp256k1-lift-x":
        chunks = "Crypto.Secp256k1.LiftXImage.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Secp256k1LiftX", ("Models.RISCV64SailDecodePoly", "Models.Secp256k1LiftXImage"),
                    instruction_chunks("Secp256k1LiftX", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "secp256k1-point-affine":
        chunks = "Crypto.Secp256k1.PointAffineImage.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Secp256k1PointAffine", ("Models.RISCV64SailDecodePoly", "Models.Secp256k1PointAffineImage"),
                    instruction_chunks("Secp256k1PointAffine", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family in {"p256-point-double", "p256-point-add", "p256-point-affine"}:
        point = "Point" + family.rsplit("-", 1)[1].title()
        module = f"P256{point}"
        chunks = f"Crypto.P256.{point}Image.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image(module, ("Models.RISCV64SailDecodePoly", f"Models.{module}Image"),
                    instruction_chunks(module, "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "p256-point-mul":
        chunks = "Crypto.P256.PointMulImage.RISCV64.instructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("P256PointMul", ("Proofs.P256PointMul.Code", "Models.P256PointMulImage"),
                    instruction_chunks("P256PointMul", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "secp256k1-point-double":
        chunks = "Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Secp256k1PointDouble", ("Models.RISCV64SailDecodePoly", "Models.Secp256k1PointDoubleImage"),
                    instruction_chunks("Secp256k1PointDouble", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "secp256k1-point-add":
        chunks = "Crypto.Secp256k1.PointAddImage.RISCV64.instructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("Secp256k1PointAdd", ("Models.RISCV64SailDecodePoly", "Models.Secp256k1PointAddImage"),
                    instruction_chunks("Secp256k1PointAdd", "instructions"),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "secp256k1-point-mul":
        chunks = "Crypto.Secp256k1.PointMulImage.RISCV64.instructions"
        legacy = "Crypto.Secp256k1.PointMul.RISCV64.decodeChunk"
        yield Image("Secp256k1PointMul", ("Proofs.Secp256k1PointMul.Code", "Models.Secp256k1PointMulImage"),
                    instruction_chunks("Secp256k1PointMul", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-batch-inverse":
        chunks = "Crypto.Kzg.BatchInverse.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("KzgBatchInverse", ("Proofs.P256PointMul.Code", "Models.KzgBatchInverseImage"),
                    instruction_chunks("KzgBatchInverse", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.instruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-quotient-in-domain":
        chunks = "Crypto.Kzg.QuotientInDomain.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("KzgQuotientInDomain", ("Proofs.P256PointMul.Code", "Models.KzgQuotientInDomainImage"),
                    instruction_chunks("KzgQuotientInDomain", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.instruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-fft":
        chunks = "Crypto.Kzg.Fft.Image.riscvInstructions"
        legacy = "Crypto.Kzg.Fft.RISCV64.decodeChunk"
        yield Image("KzgFft", ("Proofs.KzgFft.RISCVCode",),
                    instruction_chunks("KzgFft", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-proof-impl":
        chunks = "Crypto.Kzg.ProofImpl.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("KzgProofImpl", ("Proofs.P256PointMul.Code", "Models.KzgProofImplImage"),
                    instruction_chunks("KzgProofImpl", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.instruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-evaluate":
        chunks = "Crypto.Kzg.Evaluate.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("KzgEvaluate", ("Proofs.P256PointMul.Code", "Models.KzgEvaluateImage"),
                    instruction_chunks("KzgEvaluate", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.instruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-compute-verify-cell-kzg-proof-batch-challenge":
        chunks = "Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("KzgComputeVerifyCellKzgProofBatchChallenge", ("Proofs.P256PointMul.Code", "Models.KzgComputeVerifyCellKzgProofBatchChallengeImage"),
                    instruction_chunks("KzgComputeVerifyCellKzgProofBatchChallenge", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.instruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-fk20":
        chunks = "Crypto.Kzg.Fk20.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("KzgFk20", ("Proofs.P256PointMul.Code", "Models.KzgFk20Image"),
                    instruction_chunks("KzgFk20", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.instruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-g1-fft":
        chunks = "Crypto.Kzg.G1Fft.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("KzgG1Fft", ("Proofs.P256PointMul.Code", "Models.KzgG1FftImage"),
                    instruction_chunks("KzgG1Fft", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.instruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-g1-lincomb":
        chunks = "Crypto.Kzg.G1Lincomb.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("KzgG1Lincomb", ("Proofs.P256PointMul.Code", "Models.KzgG1LincombImage"),
                    instruction_chunks("KzgG1Lincomb", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.instruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-key-cache-fill":
        chunks = "Crypto.BlsKeyCacheFill.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("BlsKeyCacheFill", ("Proofs.P256PointMul.Code", "Models.BlsKeyCacheFillImage"),
                    instruction_chunks("BlsKeyCacheFill", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-eth-aggregate-pubkeys":
        chunks = "Crypto.BlsEthAggregatePubkeys.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("BlsEthAggregatePubkeys", ("Proofs.P256PointMul.Code", "Models.BlsEthAggregatePubkeysImage"),
                    instruction_chunks("BlsEthAggregatePubkeys", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-aggregate-keys":
        chunks = "Crypto.BlsAggregateKeys.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("BlsAggregateKeys", ("Proofs.P256PointMul.Code", "Models.BlsAggregateKeysImage"),
                    instruction_chunks("BlsAggregateKeys", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "bls-sk-to-pk":
        chunks = "Crypto.BlsSkToPk.Image.riscvInstructions"
        legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
        yield Image("BlsSkToPk", ("Proofs.P256PointMul.Code", "Models.BlsSkToPkImage"),
                    instruction_chunks("BlsSkToPk", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "secp256k1-sign":
        chunks = "Crypto.Secp256k1.SignImage.RISCV64.instructions"
        legacy = "Crypto.Secp256k1.ECDH.RISCV64.decodeChunk"
        yield Image("Secp256k1Sign", ("Proofs.Secp256k1ECDH.Code", "Models.Secp256k1SignImage"),
                    instruction_chunks("Secp256k1Sign", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "secp256k1-verify":
        chunks = "Crypto.Secp256k1.VerifyImage.RISCV64.instructions"
        legacy = "Crypto.Secp256k1.ECDH.RISCV64.decodeChunk"
        yield Image("Secp256k1Verify", ("Proofs.Secp256k1ECDH.Code", "Models.Secp256k1VerifyImage"),
                    instruction_chunks("Secp256k1Verify", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "p256-sign":
        chunks = "Crypto.P256.SignImage.RISCV64.instructions"
        legacy = "Crypto.P256.ECDH.RISCV64.decodeChunk"
        yield Image("P256Sign", ("Proofs.P256ECDH.Code", "Models.P256SignImage"),
                    instruction_chunks("P256Sign", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "p256-verify":
        chunks = "Crypto.P256.VerifyImage.RISCV64.instructions"
        legacy = "Crypto.P256.ECDH.RISCV64.decodeChunk"
        yield Image("P256Verify", ("Proofs.P256ECDH.Code", "Models.P256VerifyImage"),
                    instruction_chunks("P256Verify", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "secp256k1-ecdh":
        chunks = "Crypto.Secp256k1.ECDHImage.RISCV64.instructions"
        legacy = "Crypto.Secp256k1.ECDH.RISCV64.decodeChunk"
        yield Image("Secp256k1ECDH", ("Proofs.Secp256k1ECDH.Code", "Models.Secp256k1ECDHImage"),
                    instruction_chunks("Secp256k1ECDH", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "secp256k1-decompress":
        chunks = "Crypto.Secp256k1.DecompressImage.RISCV64.instructions"
        legacy = "Crypto.Secp256k1.Decompress.RISCV64.decodeChunk"
        yield Image("Secp256k1Decompress", ("Proofs.Secp256k1Decompress.Code", "Models.Secp256k1DecompressImage"),
                    instruction_chunks("Secp256k1Decompress", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "secp256k1-public-key":
        chunks = "Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions"
        legacy = "Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk"
        yield Image("Secp256k1PublicKey", ("Proofs.Secp256k1PublicKey.Code", "Models.Secp256k1PublicKeyImage"),
                    instruction_chunks("Secp256k1PublicKey", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "p256-public-key":
        chunks = "Crypto.P256.PublicKeyImage.RISCV64.instructions"
        legacy = "Crypto.P256.PublicKey.RISCV64.decodeChunk"
        yield Image("P256PublicKey", ("Proofs.P256PublicKey.Code", "Models.P256PublicKeyImage"),
                    instruction_chunks("P256PublicKey", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "p256-ecdh":
        chunks = "Crypto.P256.ECDHImage.RISCV64.instructions"
        legacy = "Crypto.P256.ECDH.RISCV64.decodeChunk"
        yield Image("P256ECDH", ("Proofs.P256ECDH.Code", "Models.P256ECDHImage"),
                    instruction_chunks("P256ECDH", "instructions"),
                    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "Crypto.X25519.Invert.RISCV64.callerInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-fr-add":
        chunks = "Crypto.Kzg.FrAdd.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("KzgFrAdd", ("Models.KzgFrAddImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("KzgFrAdd", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=12)
        return
    if family == "kzg-fr-sub":
        chunks = "Crypto.Kzg.FrSub.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("KzgFrSub", ("Models.KzgFrSubImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("KzgFrSub", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=12)
        return
    if family == "kzg-fr-mul":
        chunks = "Crypto.Kzg.FrMul.riscvInstructions"
        legacy = "Crypto.AES128CTR.RISCV64.decodeChunk"
        yield Image("KzgFrMul", ("Models.KzgFrMulImage", "Models.RISCV64SailDecodeAES"),
                    instruction_chunks("KzgFrMul", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt aesInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "aesInstruction", f"some (List.range {chunks}.length)", indexed=True, batch_size=12)
        return
    if family == "kzg-fr-canonical":
        chunks = "Crypto.Kzg.FrCanonical.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("KzgFrCanonical", ("Models.KzgFrCanonicalImage", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("KzgFrCanonical", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-fr-to-bytes":
        chunks = "Crypto.Kzg.FrToBytes.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("KzgFrToBytes", ("Models.KzgFrToBytesImage", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("KzgFrToBytes", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-fr-from-bytes":
        chunks = "Crypto.Kzg.FrFromBytes.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("KzgFrFromBytes", ("Models.KzgFrFromBytesImage", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("KzgFrFromBytes", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-fr-from-u64":
        chunks = "Crypto.Kzg.FrFromU64.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("KzgFrFromU64", ("Models.KzgFrFromU64Image", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("KzgFrFromU64", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-fr-from-digest":
        chunks = "Crypto.Kzg.FrFromDigest.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("KzgFrFromDigest", ("Models.KzgFrFromDigestImage", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("KzgFrFromDigest", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-fr-pow":
        chunks = "Crypto.Kzg.FrPow.riscvInstructions"
        legacy = "Crypto.Kzg.FrPow.RISCV64.decodeChunk"
        projection = "Crypto.X25519.Invert.RISCV64.instruction"
        yield Image("KzgFrPow", ("Proofs.KzgFrPow.RISCVLinkedCode",),
                    instruction_chunks("KzgFrPow", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-fr-inverse-qualified":
        chunks = "Crypto.Kzg.FrInverse.Qualified.riscvPrefix"
        legacy = "Crypto.Kzg.FrPow.RISCV64.decodeChunk"
        projection = "Crypto.X25519.Invert.RISCV64.instruction"
        yield Image("KzgFrInverseQualified", ("Models.KzgFrInverseQualifiedImage", "Proofs.KzgFrPow.RISCVLinkedCode"),
                    instruction_chunks("KzgFrInverseQualified", "riscvPrefix", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-blob-to-poly":
        chunks = "Crypto.Kzg.BlobToPoly.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("KzgBlobToPoly", ("Models.KzgBlobToPolyImage", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("KzgBlobToPoly", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
        return
    if family == "kzg-shift-vals":
        chunks = "Crypto.Kzg.ShiftVals.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("KzgShiftVals", ("Models.KzgShiftValsImage", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("KzgShiftVals", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-roots-of-unity-qualified":
        chunks = "Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgRootsOfUnityQualified", ("Proofs.KzgRootsOfUnity.Qualified.RISCVCode",),
                    instruction_chunks("KzgRootsOfUnityQualified", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-coset-fft":
        chunks = "Crypto.Kzg.CosetFft.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgCosetFft", ("Proofs.KzgCosetFft.RISCVCode",),
                    instruction_chunks("KzgCosetFft", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-compute-challenge":
        chunks = "Crypto.Kzg.ComputeChallenge.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgComputeChallenge", ("Proofs.KzgComputeChallenge.RISCVCode",),
                    instruction_chunks("KzgComputeChallenge", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-compute-blob-kzg-proof":
        chunks = "Crypto.Kzg.ComputeBlobKzgProof.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgComputeBlobKzgProof", ("Proofs.KzgComputeBlobKzgProof.RISCVCode",),
                    instruction_chunks("KzgComputeBlobKzgProof", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-compute-kzg-proof":
        chunks = "Crypto.Kzg.ComputeKzgProof.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgComputeKzgProof", ("Proofs.KzgComputeKzgProof.RISCVCode",),
                    instruction_chunks("KzgComputeKzgProof", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-blob-to-kzg-commitment":
        chunks = "Crypto.Kzg.BlobToKzgCommitment.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgBlobToKzgCommitment", ("Proofs.KzgBlobToKzgCommitment.RISCVCode",),
                    instruction_chunks("KzgBlobToKzgCommitment", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-compute-cells-and-kzg-proofs":
        chunks = "Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgComputeCellsAndKzgProofs", ("Proofs.KzgComputeCellsAndKzgProofs.RISCVCode",),
                    instruction_chunks("KzgComputeCellsAndKzgProofs", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-compute-cells":
        chunks = "Crypto.Kzg.ComputeCells.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgComputeCells", ("Proofs.KzgComputeCells.RISCVCode",),
                    instruction_chunks("KzgComputeCells", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-extended-cells":
        chunks = "Crypto.Kzg.ExtendedCells.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgExtendedCells", ("Proofs.KzgExtendedCells.RISCVCode",),
                    instruction_chunks("KzgExtendedCells", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-interpolate":
        chunks = "Crypto.Kzg.Interpolate.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgInterpolate", ("Proofs.KzgInterpolate.RISCVCode",),
                    instruction_chunks("KzgInterpolate", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-eval-to-coeff":
        chunks = "Crypto.Kzg.EvalToCoeff.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgEvalToCoeff", ("Proofs.KzgEvalToCoeff.RISCVCode",),
                    instruction_chunks("KzgEvalToCoeff", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-domain-qualified":
        chunks = "Crypto.Kzg.Domain.Qualified.riscvInstructions"
        legacy = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk"
        projection = "Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection"
        yield Image("KzgDomainQualified", ("Proofs.KzgDomain.Qualified.RISCVCode",),
                    instruction_chunks("KzgDomainQualified", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt {projection} {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)", projection,
                    f"some (List.range {chunks}.length)", indexed=True, batch_size=16)
        return
    if family == "kzg-bit-reversal":
        chunks = "Crypto.KzgBitReversal.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("KzgBitReversal", ("Models.KzgBitReversalImage", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("KzgBitReversal", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family == "kzg-fr-neg":
        chunks = "Crypto.KzgFrNeg.riscvInstructions"
        legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
        yield Image("KzgFrNeg", ("Models.KzgFrNegImage", "Models.RISCV64SailDecodePoly"),
                    instruction_chunks("KzgFrNeg", "riscvInstructions", has_namespace=False),
                    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
                    f"(fun idx => {legacy} {chunks}[idx]!)",
                    "polyInstruction", f"some (List.range {chunks}.length)", indexed=True)
        return
    if family in CHUNK_GROUPS:
        algo, projection, names = CHUNK_GROUPS[family]
        namespace = f"Crypto.{algo}.RISCV64"
        projection_module = {"chacha": "ChaCha", "keccak": "Keccak", "poly": "Poly", "aes": "AES"}[projection]
        for name in names:
            chunks = f"{namespace}.{name}"
            legacy = f"{namespace}.decodeChunk"
            project = f"{projection}Instruction"
            yield Image(
                f"{algo}{name.removesuffix('Instructions').capitalize()}",
                (f"Models.RISCV64SailDecode{projection_module}",),
                instruction_chunks(algo, name),
                f"(ChunkImageDecodeAt {project} {legacy} {chunks})",
                f"(fun idx => {legacy} {chunks}[idx]!)",
                project, f"some (List.range {chunks}.length)",
                indexed=True,
            )
        return
    algo, names = (
        ("HMACSHA256", ("entry", "key", "finish")) if family == "hmac-sha256"
        else ("HKDFSHA256", ("extract", "expand"))
    )
    for name in names:
        routine = f"Crypto.{algo}.RISCV64.{name}"
        yield Image(
            f"{algo}{name.title()}", ("Models.RISCV64SailDecodeHMAC", f"Models.{algo}Image"),
            routine_image(algo, name), f"(HMACImageDecodeAt {routine})",
            f"(fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound {routine} off {routine}.image.size)",
            "hmacInstruction",
            f"(instructionStarts (fun idx => {routine}.image[idx]!.toBitVec) "
            f"{routine}.image.size 0 ({routine}.image.size / 2))",
        )


def certificate(image, offset, width, word):
    bits = width * 8
    return f"""private theorem agrees_{offset:x} (s : RegisterMachine)
    (profile : DecodeProfile s) : {image.relation} s 0x{offset:x} := by
  sail_decode{bits} (0x{word:x}#{bits}) in s under profile as {image.project}
    agrees ({image.legacy_decode} 0x{offset:x})

"""


def part(image, part_id, entries):
    output = [*(f"import {module}\n" for module in image.imports), "\n", HEADER]
    for offset, width, word in entries:
        output.append(certificate(image, offset, width, word))

    offsets = ", ".join(f"0x{off:x}" for off, _, _ in entries)
    prefix = image.name.lower()
    output.append(f"""def {prefix}DecodeStarts{part_id} : List Nat := [{offsets}]

theorem {prefix}DecodePart{part_id} (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ {prefix}DecodeStarts{part_id}) : {image.relation} s off :=
  (""")
    for off, _, _ in entries:
        output.append(f"agreeCons (P := {image.relation} s) (agrees_{off:x} s profile) (\n      ")
    output.append(f"(by simp){')' * len(entries)}) off h\n\nend Crypto.RISCV64.SailPort\n")
    return "".join(output)


def aggregate(image, parts, module_prefix=""):
    name = image.name
    prefix = name.lower()
    root = f"{module_prefix}.{image.module}" if module_prefix else image.module
    imports = "".join(f"import {root}.Part{i}\n" for i in range(parts))
    starts = " ++ (".join(f"{prefix}DecodeStarts{i}" for i in range(parts)) + ")" * (parts - 1)
    branches = " | ".join(f"h{i}" for i in range(parts))
    proof = "".join(f"  · exact {prefix}DecodePart{i} s profile off h{i}\n" for i in range(parts))
    split = (
        f"  simp only [checked{name}Starts, List.mem_append] at h\n"
        f"  rcases h with {branches}\n{proof}"
        if parts > 1 else f"  exact {prefix}DecodePart0 s profile off h\n"
    )
    static_agreement = "" if name != "SHA256" else """
theorem sha256DecodeAgreesAtStarts (off : Nat) (h : off ∈ checkedSHA256Starts) :
    decodeSHAImage off = decodeAt off :=
  SHAImageDecodeAt.agrees off (sha256DecodeAtStarts decodeState decodeState_profile off h)

#print axioms sha256DecodeAgreesAtStarts
"""
    return f"""{imports}
namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checked{name}Starts : List Nat := {starts}

theorem {prefix}DecodeStartsComplete : {image.starts} = some checked{name}Starts := by
  decide +kernel

theorem {prefix}DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checked{name}Starts) : {image.relation} s off := by
{split}
#print axioms {prefix}DecodeStartsComplete
#print axioms {prefix}DecodeAtStarts
{static_agreement}
end Crypto.RISCV64.SailPort
"""


def write_generated(path, text):
    if not path.exists() or path.read_text(encoding="utf-8") != text:
        path.write_text(text, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--module-prefix", default="")
    parser.add_argument("--check", action="store_true", help="compare generated sources without writing")
    parser.add_argument(
        "--image", choices=(*IMAGE_GROUPS, "all"), default="sha256"
    )
    parser.add_argument("--batch-size", type=int, help="override the image-specific certificate batch size")
    options = parser.parse_args()
    if options.batch_size is not None and options.batch_size <= 0:
        parser.error("--batch-size must be positive")
    if options.module_prefix and not re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*", options.module_prefix):
        parser.error("--module-prefix must be a dotted Lean module name")
    # Some proof families import certificates from their own module trees.
    # Preserve explicit single-image and standalone output prefixes.
    family_prefixes = {
        "SailEd25519PublicKeyABIDecode": "Proofs.Ed25519PublicKey",
        "SailEd25519SignEntryDecode": "Proofs.Ed25519Sign.Generated",
        "SailEd25519VerifyEntryDecode": "Proofs.Ed25519Verify.Generated",
        "SailKzgCellIndicesWrappedDecode": "Proofs.KzgCellIndices.Generated",
    }
    selected = IMAGE_GROUPS if options.image == "all" else (options.image,)
    mismatch = False
    for image in (image for group in selected for image in images(group)):
        prefix = options.module_prefix
        if options.image == "all" and prefix == "Proofs.RISCV64.Generated":
            prefix = family_prefixes.get(image.module, prefix)
        directory = options.output.joinpath(*prefix.split("."))
        entries = list(image.instructions())
        if not entries:
            raise ValueError(f"{image.name} image contains no instructions")
        batch_size = image.batch_size if options.batch_size is None else options.batch_size
        parts = [entries[start:start + batch_size] for start in range(0, len(entries), batch_size)]
        modules = directory / image.module
        expected = {
            modules / f"Part{part_id}.lean": part(image, part_id, subset)
            for part_id, subset in enumerate(parts)
        }
        expected[directory / f"{image.module}.lean"] = aggregate(image, len(parts), prefix)
        if options.check:
            for path, text in expected.items():
                if not path.is_file() or path.read_text(encoding="utf-8") != text:
                    print(f"Missing or stale generated source: {path}", file=sys.stderr)
                    mismatch = True
            for path in set(modules.glob("Part*.lean")) - expected.keys():
                print(f"Unexpected generated part: {path}", file=sys.stderr)
                mismatch = True
        else:
            modules.mkdir(parents=True, exist_ok=True)
            for path, text in expected.items():
                write_generated(path, text)
    return int(mismatch)


if __name__ == "__main__":
    sys.exit(main())
