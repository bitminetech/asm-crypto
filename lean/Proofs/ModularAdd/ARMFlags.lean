import Proofs.ModularAdd.LimbArithmetic
import Proofs.Poly1305.ARM64Emit

namespace Crypto.P256.ModAdd.ARM64

open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

theorem subtract_with_borrow (a b : Word) (borrow : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) (!borrow)).1 = (subWord a b borrow).1 ∧
    (Arm64.AddWithCarry64 a (~~~b) (!borrow)).2.c = !(subWord a b borrow).2 := by
  obtain ⟨word, carry⟩ := addWithCarry64_word a (~~~b) (!borrow)
  exact ⟨word, by simpa [subWord] using carry⟩

theorem carry_word (carry : Bool) : (Arm64.AddWithCarry64 0#64 0#64 carry).1 = BitVec.ofNat 64 carry.toNat := by
  cases carry <;> decide

theorem final_carry (carry borrow : Bool) :
    (Arm64.AddWithCarry64 (BitVec.ofNat 64 carry.toNat) (~~~0#64) (!borrow)).2.c =
      decide (borrow.toNat ≤ carry.toNat) := by
  cases carry <;> cases borrow <;> decide

end Crypto.P256.ModAdd.ARM64
