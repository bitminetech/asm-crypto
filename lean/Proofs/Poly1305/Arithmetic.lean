import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Crypto.Poly1305

/-- The native implementations use three accumulator limbs and two key limbs. -/
def radix : Nat := 2 ^ 64

def modulus : Nat := 2 ^ 130 - 5

def limbs (lo mid hi : Nat) : Nat :=
  lo + radix * mid + radix ^ 2 * hi

theorem modulus_eq : modulus = 4 * radix ^ 2 - 5 := by decide

theorem modulus_positive : 0 < modulus := by decide

theorem radix_positive : 0 < radix := by decide

theorem split_word (n : Nat) : n % radix + radix * (n / radix) = n :=
  Nat.mod_add_div n radix

/-- The last shift in the multiplication folds all bits above bit 129 using
(2^{130} = 5) modulo the field modulus. -/
def foldHigh (lo mid hi : Nat) : Nat :=
  limbs lo mid (hi % 4) + 5 * (hi / 4)

theorem foldHigh_eq_mod (lo mid hi : Nat) :
    foldHigh lo mid hi % modulus = limbs lo mid hi % modulus := by
  have decompose := Nat.mod_add_div hi 4
  have prime : modulus + 5 = 4 * radix ^ 2 := by decide
  have sum : limbs lo mid hi = foldHigh lo mid hi + modulus * (hi / 4) := by
    conv_lhs => rw [← decompose]
    have recombine :
        (5 + modulus) * (hi / 4) = radix ^ 2 * (4 * (hi / 4)) := by
      rw [Nat.add_comm 5 modulus, prime]
      ring
    unfold foldHigh
    rw [Nat.add_assoc, ← Nat.add_mul, recombine]
    unfold limbs
    ring
  rw [sum, Nat.add_mul_mod_self_left]

theorem foldHigh_bound {lo mid hi : Nat} (low : lo < radix) (middle : mid < radix)
    (correction : 5 * (hi / 4) < radix) :
    foldHigh lo mid hi < 4 * radix ^ 2 + radix := by
  have upper : limbs lo mid (hi % 4) < 4 * radix ^ 2 := by
    unfold limbs
    have h := Nat.mod_lt hi (by decide : 0 < 4)
    have m := Nat.mul_le_mul_left radix (show mid ≤ radix - 1 from by omega)
    have t := Nat.mul_le_mul_left (radix ^ 2) (show hi % 4 ≤ 3 from by omega)
    norm_num [radix] at low m t ⊢
    omega
  unfold foldHigh
  omega

/-- A block uses the clamped high limb divided by four to replace the
discarded high terms of the product. -/
def products (h0 h1 h2 r0 r1 : Nat) : Nat × Nat × Nat :=
  let s1 := r1 + r1 / 4
  (h0 * r0 + h1 * s1, h0 * r1 + h1 * r0 + h2 * s1, h2 * r0)

/-- The fold performed between native loop iterations. Each product column
first contributes its carry to the next column. -/
def multiplyFold (h0 h1 h2 r0 r1 : Nat) : Nat :=
  let (d0, d1, d2) := products h0 h1 h2 r0 r1
  let middle := d1 + d0 / radix
  foldHigh (d0 % radix) (middle % radix) (d2 + middle / radix)

theorem products_congruent (h0 h1 h2 r0 r1 : Nat) (divisible : r1 % 4 = 0) :
    let (d0, d1, d2) := products h0 h1 h2 r0 r1
    limbs d0 d1 d2 % modulus =
      (limbs h0 h1 h2 * (r0 + radix * r1)) % modulus := by
  have hr : 4 * (r1 / 4) = r1 := by
    have := Nat.mod_add_div r1 4
    omega
  have prime : modulus + 5 = 4 * radix ^ 2 := by decide
  have replace : radix ^ 2 * r1 = (modulus + 5) * (r1 / 4) := by
    rw [prime]
    calc
      radix ^ 2 * r1 = radix ^ 2 * (4 * (r1 / 4)) := congrArg _ hr.symm
      _ = _ := by ring
  dsimp only [products]
  have sum :
      limbs h0 h1 h2 * (r0 + radix * r1) =
        limbs (h0 * r0 + h1 * (r1 + r1 / 4))
          (h0 * r1 + h1 * r0 + h2 * (r1 + r1 / 4)) (h2 * r0) +
        modulus * ((h1 + radix * h2) * (r1 / 4)) := by
    unfold limbs
    calc
      _ = h0 * r0 + radix * (h0 * r1 + h1 * r0) + radix ^ 2 * (h2 * r0) +
          (h1 + radix * h2) * (radix ^ 2 * r1) := by ring
      _ = h0 * r0 + radix * (h0 * r1 + h1 * r0) + radix ^ 2 * (h2 * r0) +
          (h1 + radix * h2) * ((modulus + 5) * (r1 / 4)) :=
            congrArg (fun t => _ + (h1 + radix * h2) * t) replace
      _ = _ := by
        have s1 : r1 + r1 / 4 = 5 * (r1 / 4) := by omega
        rw [s1]
        ring
  rw [sum, Nat.add_mul_mod_self_left]

theorem carry_columns (d0 d1 d2 : Nat) :
    limbs (d0 % radix) ((d1 + d0 / radix) % radix) (d2 + (d1 + d0 / radix) / radix) =
      limbs d0 d1 d2 := by
  let middle := d1 + d0 / radix
  have lower := split_word d0
  have upper := split_word middle
  change limbs (d0 % radix) (middle % radix) (d2 + middle / radix) = _
  unfold limbs
  calc
    _ = d0 % radix + radix * (middle % radix + radix * (middle / radix)) + radix ^ 2 * d2 := by ring
    _ = d0 % radix + radix * middle + radix ^ 2 * d2 := by rw [upper]
    _ = (d0 % radix + radix * (d0 / radix)) + radix * d1 + radix ^ 2 * d2 := by
      unfold middle
      ring
    _ = _ := by rw [lower]

theorem multiplyFold_eq_mod (h0 h1 h2 r0 r1 : Nat) (divisible : r1 % 4 = 0) :
    multiplyFold h0 h1 h2 r0 r1 % modulus =
      (limbs h0 h1 h2 * (r0 + radix * r1)) % modulus := by
  unfold multiplyFold
  rcases h : products h0 h1 h2 r0 r1 with ⟨d0, d1, d2⟩
  simp only [foldHigh_eq_mod, carry_columns]
  have same := products_congruent h0 h1 h2 r0 r1 divisible
  rw [h] at same
  exact same

/-- Native emit uses the low 128 bits of h or h + 5, selected by the
carry into bit 130. The bound makes one subtraction sufficient. -/
def emitWord (h s : Nat) : Nat :=
  ((if h + 5 < 4 * radix ^ 2 then h else h + 5) + s) % (radix ^ 2)

theorem emitWord_eq (h s : Nat) (bounded : h < 2 * modulus) :
    emitWord h s = (h % modulus + s) % (radix ^ 2) := by
  unfold emitWord
  have cut : modulus + 5 = 4 * radix ^ 2 := by decide
  by_cases small : h < modulus
  · rw [if_pos (by omega), Nat.mod_eq_of_lt small]
  · rw [if_neg (by omega)]
    have hGe : modulus ≤ h := Nat.le_of_not_lt small
    have once : h % modulus = h - modulus := by
      calc
        h % modulus = ((h - modulus) + modulus) % modulus := by rw [Nat.sub_add_cancel hGe]
        _ = (h - modulus) % modulus := Nat.add_mod_right _ _
        _ = h - modulus := Nat.mod_eq_of_lt (by omega)
    have fold : h + 5 + s = (h - modulus + s) + radix ^ 2 * 4 := by omega
    rw [once, fold, Nat.add_mul_mod_self_left]

end Crypto.Poly1305
