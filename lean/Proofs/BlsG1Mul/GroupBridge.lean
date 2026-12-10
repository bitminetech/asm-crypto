import Proofs.BlsG1Mul.Scalar
import Proofs.BlsG1Mul.G1Group

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul
open EthLib.Cryptography.Bls (Fp G1)

def accumulate (k : Nat) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => accumulate k n (2*a + if k.testBit n then 1 else 0)

theorem accumulate_eq (k n a : Nat) :
    accumulate k n a = a * 2^n + k % 2^n := by
  induction n generalizing a with
  | zero => simp [accumulate, Nat.mod_one]
  | succ n ih =>
    have hb : (if k.testBit n then 1 else 0) = k / 2^n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (k / 2^n) with h | h
      · simp [Nat.testBit_eq_decide_div_mod_eq, h]
      · simp [Nat.testBit_eq_decide_div_mod_eq, h]
    rw [accumulate, ih, Nat.pow_succ, Nat.mod_mul, ← hb]
    ring

theorem round_valid (k bit : Nat) (p acc : G1 Fp)
    (hp : G1.Valid p) (ha : G1.Valid acc) : G1.Valid (round k bit p acc) := by
  apply G1.valid_add (G1.valid_double ha)
  split
  · exact hp
  · exact G1.valid_zero

theorem run_valid (k n : Nat) (p acc : G1 Fp)
    (hp : G1.Valid p) (ha : G1.Valid acc) : G1.Valid (run k p n acc) := by
  induction n generalizing acc with
  | zero => exact ha
  | succ n ih => exact ih _ (round_valid k n p acc hp ha)

theorem round_toPoint (k bit : Nat) (p acc : G1 Fp)
    (hp : G1.Valid p) (ha : G1.Valid acc) :
    G1.toPoint (round k bit p acc) =
      if k.testBit bit then G1.toPoint acc + G1.toPoint acc + G1.toPoint p
      else G1.toPoint acc + G1.toPoint acc := by
  unfold round
  split
  · rw [G1.toPoint_add (G1.valid_double ha) hp, G1.toPoint_double ha]
  · rw [G1.toPoint_add (G1.valid_double ha) G1.valid_zero, G1.toPoint_double ha,
      G1.toPoint_zero, add_zero]

theorem run_toPoint (k n : Nat) (p acc : G1 Fp) (a : Nat)
    (hp : G1.Valid p) (ha : G1.Valid acc) (h : G1.toPoint acc = a • G1.toPoint p) :
    G1.toPoint (run k p n acc) = accumulate k n a • G1.toPoint p := by
  induction n generalizing acc a with
  | zero => exact h
  | succ n ih =>
    apply ih (round k n p acc) (2*a + if k.testBit n then 1 else 0)
      (round_valid k n p acc hp ha)
    rw [round_toPoint k n p acc hp ha, h]
    split <;> simp [add_nsmul, mul_nsmul, two_nsmul, nsmul_add]

/-- The 256-round native algorithm denotes EthLib scalar multiplication for
    every 256-bit scalar and every nonsingular curve representative. -/
theorem reference_toPoint (k : Nat) (p : G1 Fp) (hp : G1.Valid p) (hk : k < 2^256) :
    G1.toPoint (reference k p) = G1.toPoint (G1.mulNat p k) := by
  rw [reference, G1.toPoint_add (run_valid k 256 p G1.zero hp G1.valid_zero) G1.valid_zero,
    G1.toPoint_zero, add_zero,
    run_toPoint k 256 p G1.zero 0 hp G1.valid_zero (by simp [G1.toPoint_zero]),
    accumulate_eq, G1.toPoint_mulNat hp]
  simp only [zero_mul, zero_add]
  rw [Nat.mod_eq_of_lt hk]

/-- The two algorithms agree under EthLib projective equality for all valid points. -/
theorem reference_projective (k : Nat) (p : G1 Fp)
    (hp : G1.Valid p) (hk : k < 2^256) :
    G1.projectiveEq (reference k p) (G1.mulNat p k) = true := by
  have hleft : G1.Valid (reference k p) :=
    G1.valid_add (run_valid k 256 p G1.zero hp G1.valid_zero) G1.valid_zero
  have hright : G1.Valid (G1.mulNat p k) := G1.valid_mulNat hp k
  apply (G1.Law.projectiveEq_eq_true_iff_toPoint_eq Fp.embedding 4 hleft hright).mpr
  exact reference_toPoint k p hp hk

#print axioms reference_projective
#print axioms reference_toPoint
end Crypto.BlsG1Mul

