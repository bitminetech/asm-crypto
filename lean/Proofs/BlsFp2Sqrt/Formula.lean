import Reference.BlsFp2Sqrt
import Reference.BlsFpSqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace Crypto.BlsFp2Sqrt

open EthLib.Cryptography (BaseField FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography.Bls.Fp (modulus)
open scoped EthLib.Cryptography.Bls.Fp

def power (x : Fp) : Fp := Fp.powNat x ((modulus + 1) / 4)

def normValue (a : Fp2) : Fp := a.c0 * a.c0 + a.c1 * a.c1

def realOrDelta (a : Fp2) (s : Fp) : Fp :=
  if a.c1.isZero then a.c0 else (a.c0 + s) * (Fp.ofNat 2).inverse

def orientedRoot (u c d : Fp) : Fp2 :=
  if (c * c).beq u then ⟨c, d⟩ else ⟨d, c⟩

/-- The unconditional field operations and value selections of the native wrapper. -/
def fixedSchedule (a : Fp2) : Option Fp2 :=
  let n := normValue a
  let s := power n
  let u := realOrDelta a s
  let c := power u
  let d := a.c1 * (c + c).inverse
  if (s * s).beq n then some (orientedRoot u c d) else none

theorem power_eq (x : Fp) : power x = Fp.sqrtCandidate x :=
  (Fp.powLimbs_sqrtExponent x).symm

private theorem exponent_pos : 0 < (modulus + 1) / 4 := by decide +kernel

private theorem square_power (a : Fp) : power (a * a) * power (a * a) = a * a := by
  apply Fp.toZMod.injective
  simp only [power, Fp.powNat_eq_pow, map_mul, map_pow]
  let x := Fp.toZMod a
  let n := (modulus + 1) / 4
  change (x * x)^n * (x * x)^n = x * x
  by_cases h : x = 0
  · rw [h, zero_mul, zero_pow (Nat.ne_of_gt exponent_pos), zero_mul]
  · have exponents : 2 * (n * 2) = modulus - 1 + 2 := by decide +kernel
    calc
      (x*x)^n * (x*x)^n = x ^ (2 * (n*2)) := by
        rw [← pow_two x, ← pow_two ((x ^ 2) ^ n), ← pow_mul, ← pow_mul]
      _ = x ^ (modulus - 1) * x^2 := by rw [exponents, pow_add]
      _ = x*x := by rw [ZMod.pow_card_sub_one_eq_one h, one_mul, pow_two]

private theorem double_eq (c : Fp) : c + c = Fp.ofNat 2 * c := by
  rw [Fp.ofNat_eq_natCast]
  exact (two_mul c).symm

private theorem sqrt_option_candidate (x : Fp) :
    (Fp.sqrt x).toOption =
      if (x.sqrtCandidate * x.sqrtCandidate).beq x then some x.sqrtCandidate else none := by
  unfold Fp.sqrt
  dsimp only
  split <;> rfl

private theorem real_schedule (a : Fp2) (h : a.c1.isZero = true) :
    fixedSchedule a = some (orientedRoot a.c0 a.c0.sqrtCandidate 0) := by
  have zero : a.c1 = 0 := Fp.isZero_iff.mp h
  have square : (power (normValue a) * power (normValue a)).beq (normValue a) = true := by
    apply Fp.beq_iff.mpr
    have norm : normValue a = a.c0 * a.c0 := by rw [normValue, zero, zero_mul, add_zero]
    rw [norm]
    exact square_power a.c0
  have daughter : a.c1 * (power a.c0 + power a.c0).inverse = 0 := by rw [zero, zero_mul]
  unfold fixedSchedule realOrDelta
  dsimp only
  rw [if_pos h, if_pos square, daughter, power_eq]

private theorem some_oriented (a b c : Fp) :
    some (orientedRoot a b c) = (if (b*b).beq a then some ⟨b,c⟩ else some ⟨c,b⟩) := by
  unfold orientedRoot
  split <;> rfl

private theorem real_reference (a : Fp2) (h : a.c1.isZero = true) :
    EthLib.Cryptography.Fp2.sqrt a = some (orientedRoot a.c0 a.c0.sqrtCandidate 0) := by
  simp only [EthLib.Cryptography.Fp2.sqrt, Fp.baseField_isZero, h, if_true,
    Fp.baseField_sqrtCandidate, Fp.baseField_beq, Fp.baseField_zero]
  exact (some_oriented _ _ _).symm

def complexResult (a : Fp2) : Option Fp2 :=
  ((Fp.sqrt (normValue a)).toOption).map fun s =>
    let u := (a.c0 + s) * (Fp.ofNat 2).inverse
    let c := u.sqrtCandidate
    orientedRoot u c (a.c1 * (c + c).inverse)

private theorem nonreal_schedule (a : Fp2) (h : a.c1.isZero ≠ true) :
    fixedSchedule a = complexResult a := by
  simp only [fixedSchedule, realOrDelta, if_neg h, power_eq, complexResult, sqrt_option_candidate]
  split <;> rfl

private theorem complex_orientation (u c a1 : Fp) :
    (if (c*c).beq u then some (⟨c, a1 * (Fp.ofNat 2 * c).inverse⟩ : Fp2)
      else some ⟨a1 * (Fp.ofNat 2 * c).inverse, c⟩) =
    some (orientedRoot u c (a1 * (c+c).inverse)) := by
  rw [double_eq]
  exact (some_oriented _ _ _).symm

private def ethTail {F : Type} [BaseField F] (a : EthLib.Cryptography.Fp2 F)
    (s : F) : Option (EthLib.Cryptography.Fp2 F) :=
  let u := (a.c0 + s) * FieldOps.inverse (BaseField.ofNat 2 : F)
  let c := BaseField.sqrtCandidate u
  let d := a.c1 * FieldOps.inverse (BaseField.ofNat 2 * c)
  if FieldOps.beq (c * c) u then some ⟨c, d⟩ else some ⟨d, c⟩

private theorem generic_nonreal {F : Type} [BaseField F] (a : EthLib.Cryptography.Fp2 F)
    (h : FieldOps.isZero a.c1 ≠ true) :
    EthLib.Cryptography.Fp2.sqrt a = (BaseField.sqrt (a.c0*a.c0 + a.c1*a.c1)).bind (ethTail a) := by
  unfold EthLib.Cryptography.Fp2.sqrt
  rw [if_neg h]
  generalize BaseField.sqrt (a.c0 * a.c0 + a.c1 * a.c1) = root
  cases root with
  | none => rfl
  | some s => rfl

private theorem tail_eq (a : Fp2) (s : Fp) :
    ethTail a s = some (let u := (a.c0 + s) * (Fp.ofNat 2).inverse
                        let c := u.sqrtCandidate
                        orientedRoot u c (a.c1 * (c+c).inverse)) := by
  unfold ethTail
  dsimp only
  simp only [Fp.baseField_ofNat, Fp.baseField_inverse, Fp.baseField_sqrtCandidate, Fp.baseField_beq]
  let u := (a.c0 + s) * (Fp.ofNat 2).inverse
  exact complex_orientation u u.sqrtCandidate a.c1

private theorem bind_map {α β : Type} (root : Option α) (f : α → Option β) (g : α → β)
    (each : ∀ a, f a = some (g a)) : root.bind f = root.map g := by
  cases root with
  | none => rfl
  | some s => exact each s

private theorem nonreal_reference (a : Fp2) (h : a.c1.isZero ≠ true) :
    EthLib.Cryptography.Fp2.sqrt a = complexResult a := by
  rw [generic_nonreal a (show FieldOps.isZero a.c1 ≠ true from h), Fp.baseField_sqrt]
  exact bind_map (Fp.sqrt (normValue a)).toOption (ethTail a) _ (tail_eq a)

theorem fixedSchedule_eq (a : Fp2) : fixedSchedule a = EthLib.Cryptography.Fp2.sqrt a := by
  by_cases h : a.c1.isZero = true
  · exact (real_schedule a h).trans (real_reference a h).symm
  · exact (nonreal_schedule a h).trans (nonreal_reference a h).symm

theorem status_eq (a : Fp2) :
    (EthLib.Cryptography.Fp2.sqrt a).isSome =
      (power (normValue a) * power (normValue a)).beq (normValue a) := by
  rw [← fixedSchedule_eq]
  unfold fixedSchedule
  dsimp only
  split <;> simp_all only [Option.isSome_some, Option.isSome_none, Bool.not_eq_true]

theorem sqrt_zero : EthLib.Cryptography.Fp2.sqrt (⟨0, 0⟩ : Fp2) = some ⟨0,0⟩ := by
  have cand : (0 : Fp).sqrtCandidate = 0 := by
    rw [← power_eq, power, Fp.powNat_eq_pow, zero_pow (Nat.ne_of_gt exponent_pos)]
  rw [real_reference _ Fp.zero_isZero]
  rw [cand, orientedRoot]
  simp only [zero_mul, Fp.beq_iff.mpr rfl, if_true]

private theorem half_nonzero : (Fp.ofNat 2).inverse ≠ 0 := by
  rw [Fp.inverse_eq_inv]
  exact inv_ne_zero (by decide +kernel)

theorem denominator_nonzero {a : Fp2} {s : Fp} (nonreal : a.c1 ≠ 0)
    (check : s * s = normValue a) :
    power (realOrDelta a s) + power (realOrDelta a s) ≠ 0 := by
  have real : a.c1.isZero = false := Bool.eq_false_iff.mpr (fun h => nonreal (Fp.isZero_iff.mp h))
  have arg : realOrDelta a s ≠ 0 := by
    intro zero
    simp only [realOrDelta, real, Bool.false_eq_true, if_false] at zero
    have sum := (mul_eq_zero.mp zero).resolve_right half_nonzero
    have minus : s = -a.c0 := eq_neg_of_add_eq_zero_right (by simpa [add_comm] using sum)
    rw [normValue, minus] at check
    have ss : a.c1 * a.c1 = 0 := by
      apply add_left_cancel (a := a.c0 * a.c0)
      rw [add_zero, ← check]
      ring
    exact nonreal ((mul_eq_zero.mp ss).elim id id)
  rw [double_eq]
  exact mul_ne_zero (by decide +kernel) (by
    unfold power
    rw [Fp.powNat_eq_pow]
    exact pow_ne_zero _ arg)

end Crypto.BlsFp2Sqrt
