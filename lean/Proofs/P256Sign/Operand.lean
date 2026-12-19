import Proofs.P256Sign.Schedule
import Proofs.P256PublicKey.Arithmetic

namespace Crypto.P256.Sign
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PublicKey (valid)
open EthLib.Cryptography.Secp256r1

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

end Crypto.P256.Sign
