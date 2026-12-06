import Models.BlsFpInverseImage
import Reference.BlsFpInverse
import Proofs.BlsFpSqrt.X86Code
import Proofs.Poly1305.RISCV64Code
import Proofs.Poly1305.ARM64Code

namespace Crypto.BlsFpInverse

open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp)

def imageExponent : Crypto.BlsFpNeg.FieldElement :=
  ⟨exponentBytes, by decide⟩

theorem image_exponent_value : ofLE imageExponent = Fp.modulus - 2 := by
  set_option maxRecDepth 16384 in
    decide +kernel

theorem image_exponent_reference (input : Crypto.BlsFpNeg.FieldElement) :
    Crypto.BlsFpPow.reference input imageExponent = reference input := by
  simp only [Crypto.BlsFpPow.reference, Crypto.BlsFpPow.exponentValue, image_exponent_value,
    pow_eq_inverse, reference]

theorem arm64_decoded :
    (arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk).isSome = true := by
  decide +kernel

theorem x86_decoded :
    (x86Instructions.mapM Crypto.BlsFpSqrt.X86_64.decodeChunk).isSome = true := by
  decide +kernel

theorem riscv_straight_decoded :
    (((riscvInstructions.take 20) ++ (riscvInstructions.drop 21)).mapM
      Crypto.Poly1305.RISCV64.decodeChunk).isSome = true := by
  decide +kernel

theorem riscv_link_bytes : riscvInstructions[20]? = some #[0xe7, 0x80, 0x60, 0xe0] := by
  decide +kernel

end Crypto.BlsFpInverse
