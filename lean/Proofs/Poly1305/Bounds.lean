import Proofs.Poly1305.Arithmetic

namespace Crypto.Poly1305

/-- The ranges required for the multiply, carry and reduction instructions
to agree with their unbounded natural-number operations. -/
structure ProductBounds (h0 h1 h2 r0 r1 : Nat) : Prop where
  highByR0 : h2 * r0 < radix
  highByS1 : h2 * (r1 + r1 / 4) < radix
  loColumn : (products h0 h1 h2 r0 r1).1 < radix ^ 2
  midColumn : (products h0 h1 h2 r0 r1).2.1 +
    (products h0 h1 h2 r0 r1).1 / radix < radix * (radix / 4)
  highColumn : (products h0 h1 h2 r0 r1).2.2 +
    ((products h0 h1 h2 r0 r1).2.1 + (products h0 h1 h2 r0 r1).1 / radix) / radix < radix
  correction : 5 * (((products h0 h1 h2 r0 r1).2.2 +
    ((products h0 h1 h2 r0 r1).2.1 + (products h0 h1 h2 r0 r1).1 / radix) / radix) / 4) < radix

theorem product_bounds {h0 h1 h2 r0 r1 : Nat} (lo : h0 < radix) (mid : h1 < radix)
    (hi : h2 < 7) (lowKey : r0 < 2 ^ 60) (highKey : r1 < 2 ^ 60) :
    ProductBounds h0 h1 h2 r0 r1 := by
  let s := r1 + r1 / 4
  have small : s < 2 ^ 61 := by
    unfold s
    omega
  have high0 := Nat.mul_le_mul (show h2 ≤ 6 by omega) (Nat.le_of_lt lowKey)
  have high1 := Nat.mul_le_mul (show h2 ≤ 6 by omega) (Nat.le_of_lt small)
  have term00 := Nat.mul_le_mul lo.le lowKey.le
  have term01 := Nat.mul_le_mul mid.le small.le
  have term10 := Nat.mul_le_mul lo.le highKey.le
  have term11 := Nat.mul_le_mul mid.le lowKey.le
  let d0 := h0 * r0 + h1 * s
  let d1 := h0 * r1 + h1 * r0 + h2 * s
  have d0Bound : d0 < radix ^ 2 := by
    unfold d0
    norm_num [radix] at term00 term01 ⊢
    omega
  have d0Carry : d0 / radix < radix := by
    apply (Nat.div_lt_iff_lt_mul radix_positive).mpr
    simpa only [pow_two] using d0Bound
  have middle : d1 + d0 / radix < radix * (radix / 4) := by
    unfold d1
    norm_num [radix] at term10 term11 high1 d0Carry ⊢
    omega
  have carry : (d1 + d0 / radix) / radix < radix / 4 := by
    apply (Nat.div_lt_iff_lt_mul radix_positive).mpr
    exact Nat.mul_comm radix (radix / 4) ▸ middle
  have top : h2 * r0 + (d1 + d0 / radix) / radix < radix := by
    norm_num [radix] at high0 carry ⊢
    omega
  have reduce : 5 * ((h2 * r0 + (d1 + d0 / radix) / radix) / 4) < radix := by
    norm_num [radix] at high0 carry ⊢
    omega
  have fit0 : h2 * r0 < radix := by norm_num [radix] at high0 ⊢; omega
  have fit1 : h2 * s < radix := by norm_num [radix] at high1 ⊢; omega
  exact ⟨fit0, fit1, d0Bound, middle, top, reduce⟩

theorem multiplyFold_bound {h0 h1 h2 r0 r1 : Nat} (fit : ProductBounds h0 h1 h2 r0 r1) :
    multiplyFold h0 h1 h2 r0 r1 < 4 * radix ^ 2 + radix := by
  unfold multiplyFold
  rcases h : products h0 h1 h2 r0 r1 with ⟨d0, d1, d2⟩
  have correction := fit.correction
  rw [h] at correction
  exact foldHigh_bound (Nat.mod_lt _ radix_positive) (Nat.mod_lt _ radix_positive) correction

theorem folded_fits_emit {h : Nat} (bound : h < 4 * radix ^ 2 + radix) : h < 2 * modulus := by
  have room : 4 * radix ^ 2 + radix ≤ 2 * modulus := by decide
  exact bound.trans_le room

theorem folded_high_limb {h : Nat} (bound : h < 4 * radix ^ 2 + radix) :
    h / radix ^ 2 ≤ 4 := by
  have high : h / radix ^ 2 < 5 := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < radix ^ 2 by decide)).mpr
    exact bound.trans_le (by decide)
  omega

end Crypto.Poly1305
