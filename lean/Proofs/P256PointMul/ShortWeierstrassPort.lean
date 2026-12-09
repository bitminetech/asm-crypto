-- Adapted from ethereum/EthLib@784bccaf1632af158cbe8fd7c056137cfd6c47b8; Lean 4.29 syntax port.
import EthLib.Cryptography.ShortWeierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace EthLib.Cryptography.ShortWeierstrass

open WeierstrassCurve WeierstrassCurve.Affine

section Field

variable {F : Type*} [Field F]

/-- The curve `y^2 = x^3 + a x + b`, as a Weierstrass curve with `a_1 = a_2 = a_3 = 0`. -/
def curve (a b : F) : WeierstrassCurve.Affine F :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

variable {a b : F}

/-- The discriminant of the curve is `-16 (4 a^3 + 27 b^2)`. -/
theorem discriminant_eq (a b : F) : (curve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, curve]
  ring

/-- The equation of the curve. -/
theorem equation_iff (x y : F) : (curve a b).Equation x y ↔ y * y = x * x * x + a * x + b := by
  rw [Affine.equation_iff]
  simp only [curve]
  constructor <;> intro h <;> linear_combination h

/-- On a smooth curve, every solution of the equation is a nonsingular point. -/
theorem nonsingular_of_eq [(curve a b).IsElliptic] {x y : F}
    (h : y * y = x * x * x + a * x + b) : (curve a b).Nonsingular x y :=
  equation_iff_nonsingular.mp ((equation_iff x y).mpr h)

/-- The negation of a point negates `y`, since `a_1 = a_3 = 0`. -/
@[simp] theorem negY_eq (x y : F) : (curve a b).negY x y = -y := by
  simp [Affine.negY, curve]

/-- Two points of the curve with the same `x` are equal or opposite. -/
theorem y_eq_or_eq_neg {x y1 y2 : F} (h1 : y1 * y1 = x * x * x + a * x + b)
    (h2 : y2 * y2 = x * x * x + a * x + b) : y2 = y1 ∨ y2 = -y1 := by
  have : (y2 - y1) * (y2 + y1) = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

variable [DecidableEq F]

/-- Rule 3: opposite points sum to `0`. -/
theorem add_of_y_eq_neg {x y1 y2 : F} (h1 : (curve a b).Nonsingular x y1) (h2 : (curve a b).Nonsingular x y2)
    (hy : y2 = -y1) : Point.some _ _ h1 + Point.some _ _ h2 = 0 :=
  Point.add_of_Y_eq rfl (by rw [negY_eq, hy, neg_neg])

/-- Rule 4: two points with different `x` add along the chord.

Its slope is `l = (y2 - y1) / (x2 - x1)`. -/
theorem add_of_x_ne {x1 y1 x2 y2 : F} (h1 : (curve a b).Nonsingular x1 y1) (h2 : (curve a b).Nonsingular x2 y2)
    (hx : x1 ≠ x2) {l x3 y3 : F} (hl : l = (y2 - y1) * (x2 - x1)⁻¹) (hx3 : x3 = l * l - x1 - x2)
    (hy3 : y3 = l * (x1 - x3) - y1) : ∃ h3, Point.some _ _ h1 + Point.some _ _ h2 = Point.some x3 y3 h3 := by
  have hslope : (curve a b).slope x1 x2 y1 y2 = l := by
    rw [slope_of_X_ne hx, hl, div_eq_mul_inv, ← neg_sub x2 x1, inv_neg, ← neg_sub y2 y1]
    ring
  have hX : x3 = (curve a b).addX x1 x2 ((curve a b).slope x1 x2 y1 y2) := by
    rw [hslope, hx3]
    simp only [Affine.addX, curve]
    ring
  have hY : y3 = (curve a b).addY x1 x2 y1 ((curve a b).slope x1 x2 y1 y2) := by
    rw [Affine.addY, Affine.negAddY, negY_eq, ← hX, hy3, hslope]
    ring
  subst hX hY
  exact ⟨_, Point.add_of_X_ne hx⟩

/-- Rule 5: a point whose `y` differs from `-y` doubles along the tangent.

Its slope is `l = (3 x^2 + a) / (2 y)`. -/
theorem add_self_of_y_ne {x y : F} (h : (curve a b).Nonsingular x y) (hy : y ≠ -y) {l x3 y3 : F}
    (hl : l = (3 * x * x + a) * (2 * y)⁻¹) (hx3 : x3 = l * l - x - x) (hy3 : y3 = l * (x - x3) - y) :
    ∃ h3, Point.some _ _ h + Point.some _ _ h = Point.some x3 y3 h3 := by
  have hne : y ≠ (curve a b).negY x y := by rwa [negY_eq]
  have hslope : (curve a b).slope x x y y = l := by
    rw [slope_of_Y_ne rfl hne, hl, negY_eq]
    simp only [curve]
    ring
  have hX : x3 = (curve a b).addX x x ((curve a b).slope x x y y) := by
    rw [hslope, hx3]
    simp only [Affine.addX, curve]
    ring
  have hY : y3 = (curve a b).addY x x y ((curve a b).slope x x y y) := by
    rw [Affine.addY, Affine.negAddY, negY_eq, ← hX, hy3, hslope]
    ring
  subst hX hY
  exact ⟨_, Point.add_self_of_Y_ne hne⟩

end Field

section Points

variable {F : Type} [Add F] [Sub F] [Mul F] [Neg F] [OfNat F 0] [OfNat F 2] [OfNat F 3]
  [DecidableEq F] [Params F] {K : Type} [Field K]

/-- A map from the field of a specification into a field, for the curve with coefficients `A, B`.

It is injective, and it keeps the operations and the numerals of the addition rule.

It sends the inverse of the specification to the inverse of the field, and `a, b` to `A, B`. -/
structure Embedding (f : F → K) (A B : K) : Prop where
  /-- Distinct elements stay distinct. -/
  injective : Function.Injective f
  /-- Sums are kept. -/
  map_add : ∀ x y, f (x + y) = f x + f y
  /-- Differences are kept. -/
  map_sub : ∀ x y, f (x - y) = f x - f y
  /-- Products are kept. -/
  map_mul : ∀ x y, f (x * y) = f x * f y
  /-- Negations are kept. -/
  map_neg : ∀ x, f (-x) = -f x
  /-- `0` maps to `0`. -/
  map_zero : f 0 = 0
  /-- `2` maps to `2`. -/
  map_two : f 2 = 2
  /-- `3` maps to `3`. -/
  map_three : f 3 = 3
  /-- The inverse of the specification is the inverse of the field. -/
  map_inv : ∀ x, f (Params.inv x) = (f x)⁻¹
  /-- The coefficient `a` maps to `A`. -/
  map_a : f Params.a = A
  /-- The constant term `b` maps to `B`. -/
  map_b : f Params.b = B

namespace Point

variable {A B : K} {f : F → K}

variable (A B f) in
/-- The group element of a point, through a map of its field.

A pair off the curve has none, and goes to `0`.

The group-law theorems assume the point is on the curve. -/
def toPoint [DecidableEq K] [(curve A B).IsElliptic] : Point F → (curve A B).Point
  | infinity => 0
  | affine x y =>
    if h : f y * f y = f x * f x * f x + A * f x + B then .some _ _ (nonsingular_of_eq h) else 0

/-- The curve test, as an equation in the field. -/
theorem isOnCurve_affine (hf : Embedding f A B) (x y : F) :
    (affine x y).isOnCurve = true ↔ f y * f y = f x * f x * f x + A * f x + B := by
  simp only [isOnCurve, rhs, beq_iff_eq]
  rw [← hf.injective.eq_iff]
  split_ifs with ha
  · -- When `a = 0`, the rule skips the term `a x`, which is `0` in the field.
    rw [← hf.map_a, ha, hf.map_zero, zero_mul, add_zero]
    simp only [hf.map_add, hf.map_mul, hf.map_b]
  · simp only [hf.map_add, hf.map_mul, hf.map_a, hf.map_b]

theorem isOnCurve_neg (hf : Embedding f A B) {p : Point F} (h : p.isOnCurve = true) :
    (-p).isOnCurve = true := by
  cases p with
  | infinity => rfl
  | affine x y =>
    show (affine x (-y)).isOnCurve = true
    rw [isOnCurve_affine hf] at h ⊢
    rw [hf.map_neg, neg_mul_neg]
    exact h

variable [DecidableEq K] [(curve A B).IsElliptic]

theorem toPoint_affine (hf : Embedding f A B) {x y : F} (h : (affine x y).isOnCurve = true) :
    toPoint A B f (affine x y) =
      .some _ _ (nonsingular_of_eq ((isOnCurve_affine hf x y).mp h)) :=
  dif_pos ((isOnCurve_affine hf x y).mp h)

omit [Add F] [Sub F] [Mul F] [Neg F] [OfNat F 0] [OfNat F 2] [OfNat F 3] [DecidableEq F]
  [Params F] in
@[simp] theorem toPoint_infinity : toPoint A B f infinity = 0 := rfl

theorem toPoint_neg (hf : Embedding f A B) {p : Point F} (h : p.isOnCurve = true) :
    toPoint A B f (-p) = -toPoint A B f p := by
  cases p with
  | infinity => exact neg_zero.symm
  | affine x y =>
    show toPoint A B f (affine x (-y)) = _
    rw [toPoint_affine hf h, toPoint_affine hf (isOnCurve_neg hf h), Affine.Point.neg_some]
    simp only [negY_eq, hf.map_neg]

/-! ### Addition -/

/-- A pair that maps to the coordinates of a group element is on the curve, and is that element. -/
private theorem affine_of_eq (hf : Embedding f A B) {x3 y3 : F} {P : (curve A B).Point}
    (h : ∃ h3, P = .some (f x3) (f y3) h3) :
    (affine x3 y3).isOnCurve = true ∧ toPoint A B f (affine x3 y3) = P := by
  obtain ⟨h3, rfl⟩ := h
  have hc : (affine x3 y3).isOnCurve = true :=
    (isOnCurve_affine hf x3 y3).mpr ((equation_iff _ _).mp h3.1)
  exact ⟨hc, toPoint_affine hf hc⟩

/-- The rule for two points of the curve, both away from infinity. -/
private theorem add_affine (hf : Embedding f A B) {x1 y1 x2 y2 : F}
    (h1 : (affine x1 y1).isOnCurve = true) (h2 : (affine x2 y2).isOnCurve = true) :
    (affine x1 y1 + affine x2 y2).isOnCurve = true ∧
      toPoint A B f (affine x1 y1 + affine x2 y2) =
        toPoint A B f (affine x1 y1) + toPoint A B f (affine x2 y2) := by
  have e1 := (isOnCurve_affine hf x1 y1).mp h1
  have e2 := (isOnCurve_affine hf x2 y2).mp h2
  rw [toPoint_affine hf h1, toPoint_affine hf h2]
  show (add (affine x1 y1) (affine x2 y2)).isOnCurve = true ∧
    toPoint A B f (add (affine x1 y1) (affine x2 y2)) = _
  simp only [add]
  by_cases hx : x1 = x2
  · subst hx
    rw [if_pos rfl]
    by_cases hy : y2 = -y1
    · -- Rule 3: opposite points sum to `O`.
      rw [if_pos hy, add_of_y_eq_neg _ _ (by rw [hy, hf.map_neg])]
      exact ⟨rfl, rfl⟩
    · -- Same `x`, not opposite: the points are equal, and rule 5 doubles.
      rw [if_neg hy]
      have hy2 : y2 = y1 := by
        rcases y_eq_or_eq_neg e1 e2 with h | h
        · exact hf.injective h
        · exact absurd (hf.injective (h.trans (hf.map_neg y1).symm)) hy
      subst hy2
      have hne : f y2 ≠ -f y2 := fun h => hy (hf.injective (by rw [hf.map_neg]; exact h))
      -- The numerator of the tangent's slope maps to `3 x^2 + A`, also when the rule skips `a`.
      have hn : f (if (Params.a : F) = 0 then 3 * x1 * x1 else 3 * x1 * x1 + Params.a) =
          3 * f x1 * f x1 + A := by
        split_ifs with ha
        · rw [← hf.map_a, ha, hf.map_zero, add_zero, hf.map_mul, hf.map_mul, hf.map_three]
        · rw [hf.map_add, hf.map_mul, hf.map_mul, hf.map_three, hf.map_a]
      refine affine_of_eq hf (add_self_of_y_ne (l := f ((if (Params.a : F) = 0 then 3 * x1 * x1
        else 3 * x1 * x1 + Params.a) * Params.inv (2 * y2))) _ hne ?_ ?_ ?_)
      · rw [hf.map_mul, hn, hf.map_inv, hf.map_mul, hf.map_two]
      all_goals simp only [hf.map_mul, hf.map_sub]
  · -- Rule 4: different `x`, the chord.
    rw [if_neg hx]
    have hX : f x1 ≠ f x2 := fun h => hx (hf.injective h)
    refine affine_of_eq hf
      (add_of_x_ne (l := f ((y2 - y1) * Params.inv (x2 - x1))) _ _ hX ?_ ?_ ?_)
    · rw [hf.map_mul, hf.map_inv, hf.map_sub, hf.map_sub]
    all_goals simp only [hf.map_mul, hf.map_sub]

theorem isOnCurve_add (hf : Embedding f A B) {p q : Point F} (hp : p.isOnCurve = true)
    (hq : q.isOnCurve = true) : (p + q).isOnCurve = true := by
  cases p with
  | infinity => exact hq
  | affine x1 y1 =>
    cases q with
    | infinity => exact hp
    | affine x2 y2 => exact (add_affine hf hp hq).1

theorem toPoint_add (hf : Embedding f A B) {p q : Point F} (hp : p.isOnCurve = true)
    (hq : q.isOnCurve = true) : toPoint A B f (p + q) = toPoint A B f p + toPoint A B f q := by
  cases p with
  | infinity => exact (zero_add _).symm
  | affine x1 y1 =>
    cases q with
    | infinity => exact (add_zero _).symm
    | affine x2 y2 => exact (add_affine hf hp hq).2


/-- Two points on the curve with the same group element are equal. -/
theorem toPoint_inj (hf : Embedding f A B) {p q : Point F} (hp : p.isOnCurve = true)
    (hq : q.isOnCurve = true) : toPoint A B f p = toPoint A B f q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  cases p with
  | infinity =>
    cases q with
    | infinity => rfl
    | affine x y => rw [toPoint_affine hf hq] at h; cases h
  | affine x1 y1 =>
    cases q with
    | infinity => rw [toPoint_affine hf hp] at h; cases h
    | affine x2 y2 =>
      rw [toPoint_affine hf hp, toPoint_affine hf hq, Affine.Point.some.injEq] at h
      rw [hf.injective h.1, hf.injective h.2]


end Point
end Points
end EthLib.Cryptography.ShortWeierstrass
