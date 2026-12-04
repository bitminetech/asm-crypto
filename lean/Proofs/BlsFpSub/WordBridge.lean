import Proofs.BlsFpSub.Limbs
import Proofs.ModularAdd.LimbArithmetic

namespace Crypto.BlsFpSub

open Crypto.X25519.Add (Word)

theorem subWord_agrees (a b : Word) (borrow : Bool) :
    Crypto.P256.ModAdd.subWord a b borrow = Crypto.Curve25519Sub.subWord a b borrow := by
  let x := Crypto.P256.ModAdd.subWord a b borrow
  let y := Crypto.Curve25519Sub.subWord a b borrow
  have left := Crypto.P256.ModAdd.subWord_value a b borrow
  have right := Crypto.Curve25519Sub.subWord_value a b borrow
  change x.1.toNat + b.toNat + borrow.toNat = a.toNat + 2 ^ 64 * x.2.toNat at left
  change y.1.toNat + b.toNat + borrow.toNat = a.toNat + 2 ^ 64 * y.2.toNat at right
  have xBound := x.1.isLt
  have yBound := y.1.isLt
  have flag : x.2 = y.2 := by
    cases hx : x.2 <;> cases hy : y.2 <;>
      simp only [hx, hy, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at left right ⊢ <;>
      first | rfl | omega
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_) flag
  change x.1.toNat = y.1.toNat
  rw [flag] at left
  omega

end Crypto.BlsFpSub
