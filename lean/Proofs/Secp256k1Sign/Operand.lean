import Proofs.Secp256k1Sign.Schedule
import Proofs.Secp256k1PublicKey.Arithmetic

namespace Crypto.Secp256k1.Sign
open Crypto.P256.ModAdd (Words)
open Crypto.Secp256k1.PublicKey (valid)
open EthLib.Cryptography.Secp256k1

def safeWords (w : Words) : Words :=
  if valid w.value then w else ⟨1, 0, 0, 0⟩

theorem safeWords_value (w : Words) : (safeWords w).value = (operand w.value).val := by
  have iff : valid w.value = true ↔ 0 < w.value ∧ w.value < Fn.modulus := by
    simp [valid, PublicKey.order, Fn.modulus]
  unfold safeWords operand
  by_cases h : valid w.value = true
  · rw [if_pos h, dif_pos (iff.mp h)]
  · rw [if_neg h, dif_neg (mt iff.mpr h)]
    rfl

end Crypto.Secp256k1.Sign
