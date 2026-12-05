import Proofs.BlsFp6Mul.Memory
import Proofs.BlsFp2Mul.ARMClaim
import Proofs.BlsFpMul.Words

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (limbs limbs_value)
open Crypto.Kzg.FrMul (pack)

theorem scalar_words (mem : Arm64.Memory) (base : Word) :
    Crypto.BlsFp2Mul.ARM64.readWords mem base 6 = limbs (readWords mem base) := by
  change (List.range 6).map (fun i => mem.read64 (base + BitVec.ofNat 64 (8*i))) = _
  rw [show List.range 6 = [0,1,2,3,4,5] from rfl]
  simp only [List.map_cons, List.map_nil, limbs, readWords]
  change mem.read64 (base + 0#64) :: _ = mem.read64 base :: _
  rw [BitVec.add_zero]
  rfl

theorem packed_words (mem : Arm64.Memory) (base : Word) :
    pack (Crypto.BlsFp2Mul.ARM64.readWords mem base 6) = (readWords mem base).value := by
  rw [scalar_words, limbs_value]

theorem packed_coefficients (mem : Arm64.Memory) (base : Word) :
    Crypto.BlsFp2Mul.ARM64.values mem base = (readFp2 mem base).values := by
  unfold Crypto.BlsFp2Mul.ARM64.values
  exact Prod.ext (packed_words mem base) (packed_words mem (base + 48#64))

theorem encoded_representation (mem : Arm64.Memory) (base : Word) :
    Crypto.BlsFp6MulV.representative (Crypto.BlsFp2Mul.ARM64.encoded mem base) = (readFp2 mem base).values := by
  unfold Crypto.BlsFp6MulV.representative Crypto.BlsFp2Mul.ARM64.encoded
  rw [Crypto.BlsFp2Mul.ARM64.decode_coefficient, Crypto.BlsFp2Mul.ARM64.decode_coefficient,
    packed_words, packed_words]
  rfl

end Crypto.BlsFp6Mul.ARM64
