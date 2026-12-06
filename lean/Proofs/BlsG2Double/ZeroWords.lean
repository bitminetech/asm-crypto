import Proofs.BlsG2Double.Output

set_option autoImplicit false

namespace Crypto.BlsG2Double

open Crypto.BlsFpNeg (Words)

theorem zero_reduce (w : Words) : w.orReduce = 0 ↔ w.value = 0 := by
  have orZero (a b : BitVec 64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [Words.orReduce, orZero, and_assoc]
  simp only [← BitVec.toNat_inj]
  change (w.w0.toNat = 0 ∧ w.w1.toNat = 0 ∧ w.w2.toNat = 0 ∧ w.w3.toNat = 0 ∧
    w.w4.toNat = 0 ∧ w.w5.toNat = 0) ↔ w.value = 0
  simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    simp [h0, h1, h2, h3, h4, h5]
  · intro h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem zero_components (x y : Words) :
    ((x.orReduce ||| y.orReduce) == 0#64) = zeroPair (x.value, y.value) := by
  unfold zeroPair
  dsimp only
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, BitVec.or_eq_zero_iff,
    show (0#64) = 0 from rfl, zero_reduce, zero_reduce]

end Crypto.BlsG2Double
