import Proofs.P256ModPow.WordBits
import Reference.Secp256k1PointMul

namespace Crypto.Secp256k1.PointMul

open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModPow (limbAt exponent_bit)

/-- The three targets all mask the register shift count to six bits. -/
theorem scalar_limb_bit (w : Words) (bit : Fin 256) :
    (limbAt w (bit.val / 64)).getLsbD (bit.val % 64) = w.value.testBit bit.val :=
  exponent_bit w bit

/-- The XOR/AND/XOR sequence chooses a word without a secret-dependent branch. -/
theorem select_word (bit : Bool) (prior candidate : BitVec 64) :
    prior ^^^ ((candidate ^^^ prior) &&& -(if bit then 1#64 else 0#64)) =
      if bit then candidate else prior := by
  cases bit
  · simp
  · change prior ^^^ ((candidate ^^^ prior) &&& BitVec.allOnes 64) = candidate
    rw [BitVec.and_allOnes, BitVec.xor_comm candidate prior, ← BitVec.xor_assoc, BitVec.xor_self,
      BitVec.zero_xor]

theorem run_succ (scalar : Nat) (base current : Point) (n : Nat) :
    run scalar base (n + 1) current =
      run scalar base n (round scalar base n current) := rfl

end Crypto.Secp256k1.PointMul
