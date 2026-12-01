import Proofs.Poly1305.Residue

namespace Crypto.Poly1305

theorem split_limbs (n : Nat) :
    limbs (n % radix) (n / radix % radix) (n / radix ^ 2) = n := by
  have high : n / radix ^ 2 = n / radix / radix := by
    rw [pow_two, Nat.div_div_eq_div_mul]
  rw [high]
  unfold limbs
  calc
    _ = n % radix + radix * (n / radix % radix + radix * (n / radix / radix)) := by ring
    _ = n % radix + radix * (n / radix) := by rw [split_word (n / radix)]
    _ = n := split_word n

/-- The unnormalized accumulator stored by the native block loop. -/
def foldedStep (r0 r1 accumulator message : Nat) (pad : Bool) : Nat :=
  let n := accumulator + message + if pad then radix ^ 2 else 0
  multiplyFold (n % radix) (n / radix % radix) (n / radix ^ 2) r0 r1

theorem foldedStep_reference (r0 r1 h message : Nat) (pad : Bool) (clamped : r1 % 4 = 0) :
    foldedStep r0 r1 h message pad % modulus =
      absorbStep (r0 + radix * r1) h (message + if pad then radix ^ 2 else 0) := by
  unfold foldedStep absorbStep
  rw [multiplyFold_eq_mod _ _ _ _ _ clamped, split_limbs, Nat.add_assoc]

theorem foldedStep_bound (r0 r1 h message : Nat) (pad : Bool)
    (acc : h < 4 * radix ^ 2 + radix) (m : message < radix ^ 2)
    (lo : r0 < 2 ^ 60) (hi : r1 < 2 ^ 60) :
    foldedStep r0 r1 h message pad < 4 * radix ^ 2 + radix := by
  unfold foldedStep
  let n := h + message + if pad then radix ^ 2 else 0
  have square : radix < radix ^ 2 := by decide
  have room : n < 7 * radix ^ 2 := by
    cases pad <;> simp only [n, Bool.false_eq_true, if_false, if_true] <;> omega
  have top : n / radix ^ 2 < 7 :=
    (Nat.div_lt_iff_lt_mul (show 0 < radix ^ 2 by decide)).mpr room
  exact multiplyFold_bound (product_bounds (Nat.mod_lt _ radix_positive)
    (Nat.mod_lt _ radix_positive) top lo hi)

end Crypto.Poly1305
