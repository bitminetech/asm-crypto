import Proofs.Secp256k1PublicKey.Addition

namespace Crypto.Secp256k1.PublicKey

open EthLib.Cryptography.Secp256k1 (Fp Fn Point)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem generator_nonzero {n : Nat} (hn : 0 < n) (h : n < order) :
    n • Point.generator.toPoint ≠ 0 := by
  intro zero
  have div := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
  rw [Point.addOrderOf_generator] at div
  exact Nat.not_dvd_of_pos_of_lt hn h div

private theorem prefix_step (n k : Nat) :
    k / 2^n = k / 2^(n+1) + k / 2^(n+1) + (if k.testBit n then 1 else 0) := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  split <;> simp_all only [decide_eq_true_eq] <;> omega

/-- At each bit the accumulated point represents the already consumed prefix.
    An addition has a strictly positive prefix below the generator order. -/
theorem run_rep (k : Nat) (hk : k < order) (n : Nat) (p : PointMul.Point) (a : Point)
    (rep : Rep p a) (onCurve : a.isOnCurve = true)
    (accum : a.toPoint = (k / 2^n) • Point.generator.toPoint) :
    ∃ r : Point, Rep (PointMul.run k generator n p) r ∧ r.isOnCurve = true ∧
      r.toPoint = k • Point.generator.toPoint := by
  induction n generalizing p a with
  | zero => exact ⟨a, rep, onCurve, by simpa using accum⟩
  | succ n ih =>
    have hd := double_rep rep onCurve
    have onD := Point.isOnCurve_add onCurve onCurve
    have d := Point.toPoint_add onCurve onCurve
    rw [accum] at d
    have step := prefix_step n k
    rw [PointMul.run, PointMul.round]
    split
    · rename_i bit
      rw [if_pos bit] at step
      have sum : (a + a + Point.generator).toPoint = (k / 2^n) • Point.generator.toPoint := by
        rw [Point.toPoint_add onD Point.isOnCurve_generator, d, step, add_nsmul, add_nsmul, one_nsmul]
      have nz : a + a + Point.generator ≠ Point.infinity := by
        intro bad
        rw [bad, Point.toPoint_infinity] at sum
        exact generator_nonzero (n := k / 2^n) (by rw [step]; exact Nat.succ_pos _) (lt_of_le_of_lt (Nat.div_le_self k _) hk) sum.symm
      exact ih _ _ (add_rep hd generator_rep onD Point.isOnCurve_generator nz)
        (Point.isOnCurve_add onD Point.isOnCurve_generator) sum
    · rename_i bit
      rw [if_neg bit, Nat.add_zero] at step
      exact ih _ _ hd onD (by rw [step, add_nsmul, d])

theorem scalar_rep (k : Fn) :
    Rep (PointMul.reference k.val generator) (Point.mul k Point.generator) := by
  have start : Point.infinity.toPoint = (k.val / 2^256) • Point.generator.toPoint := by
    rw [Point.toPoint_infinity, Nat.div_eq_of_lt (k.isLt.trans (by decide +kernel)), zero_nsmul]
  obtain ⟨a, rep, onA, image⟩ := run_rep k.val k.isLt 256 _ _ infinity_rep rfl start
  have eq := (Point.toPoint_inj onA (Point.isOnCurve_mul k Point.isOnCurve_generator)).mp
    (image.trans (Point.toPoint_mul k Point.isOnCurve_generator).symm)
  rw [← eq]
  exact rep

end Crypto.Secp256k1.PublicKey
