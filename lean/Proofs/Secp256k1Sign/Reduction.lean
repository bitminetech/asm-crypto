import Proofs.Secp256k1Sign.Operand

namespace Crypto.Secp256k1.Sign
open Crypto.P256.ModAdd (Words B subLimbs subLimbs_value)
open PublicKey (order orderWords orderWords_value)
open Crypto.Kzg.FrFromBytes (borrow_limbs)

/-- Both bits2octets and the affine x-coordinate start with a 256-bit value. -/
def reduceOrder (x : Words) : Words :=
  let d := subLimbs x orderWords
  if d.2 then x else d.1

theorem reduceOrder_value (x : Words) : (reduceOrder x).value = x.value % order := by
  have cmp := borrow_limbs x orderWords
  have eq := subLimbs_value x orderWords
  rw [orderWords_value] at cmp eq
  unfold reduceOrder
  dsimp only
  split
  · next h => exact (Nat.mod_eq_of_lt (cmp.mp h)).symm
  · next h =>
      have ge := Nat.le_of_not_lt (mt cmp.mpr h)
      have hi : x.value < order + order := lt_of_lt_of_le x.value_lt (by decide +kernel)
      simp [h] at eq
      rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (by omega : x.value - order < order)]
      omega

theorem reduceOrder_zero (x : Words) :
    PublicKey.limbOr (reduceOrder x) = 0#64 ↔ x.value % order = 0 := by
  rw [PublicKey.limbOr_zero, reduceOrder_value]

end Crypto.Secp256k1.Sign
