import Proofs.BlsFp2Mul.ReductionCarry
import Proofs.Curve25519Sub.Limbs

namespace Crypto.BlsFp2Mul

open Crypto.Poly1305 (Word)
open Crypto.Curve25519Sub (subWord subWord_value)
open Crypto.Kzg.FrMul (pack pack_lt wordRadix addWords addWords_value addWords_length)
open Crypto.BlsFpNeg (modulus)

def subtractWords : List Word → List Word → Bool → List Word × Bool
  | x :: xs, y :: ys, borrow =>
      let low := subWord x y borrow
      let high := subtractWords xs ys low.2
      (low.1 :: high.1, high.2)
  | _, _, borrow => ([], borrow)

theorem subtractWords_length (xs ys : List Word) (borrow : Bool) (size : xs.length = ys.length) :
    (subtractWords xs ys borrow).1.length = xs.length := by
  induction xs generalizing ys borrow with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys => simp [subtractWords, ih, Nat.succ.inj size]

theorem subtractWords_value (xs ys : List Word) (borrow : Bool) (size : xs.length = ys.length) :
    pack (subtractWords xs ys borrow).1 + pack ys + borrow.toNat =
      pack xs + wordRadix ^ xs.length * (subtractWords xs ys borrow).2.toNat := by
  induction xs generalizing ys borrow with
  | nil =>
    cases ys with
    | nil => simp [pack, subtractWords]
    | cons _ _ => simp at size
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      have lower := subWord_value x y borrow
      change (subWord x y borrow).1.toNat + y.toNat + borrow.toNat =
        x.toNat + wordRadix * (subWord x y borrow).2.toNat at lower
      have upper := ih ys (subWord x y borrow).2 (Nat.succ.inj size)
      have combined := congrArg (wordRadix * ·) upper
      simp only [Nat.mul_add] at combined
      simp only [subtractWords, pack, List.length_cons]
      have scale : wordRadix ^ (xs.length + 1) = wordRadix * (wordRadix ^ xs.length) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [scale, Nat.mul_assoc]
      omega

theorem subtractWords_borrow (xs ys : List Word) (size : xs.length = ys.length) :
    (subtractWords xs ys false).2 = decide (pack xs < pack ys) := by
  have eq := subtractWords_value xs ys false size
  have bound := pack_lt (subtractWords xs ys false).1
  rw [subtractWords_length xs ys false size] at bound
  cases h : (subtractWords xs ys false).2 with
  | false =>
    simp only [h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at eq
    simp [show ¬pack xs < pack ys by omega]
  | true =>
    simp only [h, Bool.toNat_false, Nat.add_zero, Bool.toNat_true, Nat.mul_one] at eq
    simp [show pack xs < pack ys by omega]

theorem subtractWords_no_borrow (xs ys : List Word) (size : xs.length = ys.length)
    (enough : pack ys ≤ pack xs) :
    pack (subtractWords xs ys false).1 = pack xs - pack ys := by
  have eq := subtractWords_value xs ys false size
  rw [subtractWords_borrow xs ys size] at eq
  simp [Nat.not_lt.mpr enough] at eq
  omega

def maskCorrection (borrow : Bool) (pool : List Word) : List Word :=
  pool.map (fun w => w &&& (if borrow then BitVec.allOnes 64 else 0))

private theorem pack_replicate_zero (n : Nat) : pack (List.replicate n (0#64)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pack, ih]

private theorem mask_correction_value (borrow : Bool) (pool : List Word) :
    pack (maskCorrection borrow pool) = if borrow then pack pool else 0 := by
  cases borrow
  · simp [maskCorrection, List.map_const', pack_replicate_zero]
  · have ones (w : Word) : w &&& (18446744073709551615#64) = w := BitVec.and_allOnes
    simp [maskCorrection, ones]

theorem correct_subtraction (xs ys pool : List Word)
    (sx : xs.length = 12) (sy : ys.length = 12) (sp : pool.length = 12)
    (xb : pack xs < modulus * modulus) (yb : pack ys < modulus * modulus)
    (poolValue : pack pool = modulus * modulus) :
    let diff := subtractWords xs ys false
    pack (addWords diff.1 (maskCorrection diff.2 pool) false).1 =
      if pack ys ≤ pack xs then pack xs - pack ys else pack xs + modulus * modulus - pack ys := by
  let diff := subtractWords xs ys false
  let corrected := addWords diff.1 (maskCorrection diff.2 pool) false
  have size : xs.length = ys.length := sx.trans sy.symm
  have diffSize : diff.1.length = 12 := (subtractWords_length xs ys false size).trans sx
  have maskSize : (maskCorrection diff.2 pool).length = 12 := by simp [maskCorrection, sp]
  have compatible : diff.1.length = (maskCorrection diff.2 pool).length := diffSize.trans maskSize.symm
  have sub := subtractWords_value xs ys false size
  have subEq : pack diff.1 + pack ys = pack xs + wordRadix ^ 12 * diff.2.toNat := by
    simpa only [diff, sx, Bool.toNat_false, Nat.add_zero] using sub
  have borrow : diff.2 = decide (pack xs < pack ys) := subtractWords_borrow xs ys size
  have add := addWords_value diff.1 (maskCorrection diff.2 pool) false compatible
  have addEq : pack corrected.1 + wordRadix ^ 12 * corrected.2.toNat =
      pack diff.1 + (if diff.2 then modulus * modulus else 0) := by
    simpa only [corrected, diffSize, mask_correction_value, poolValue, Bool.toNat_false, Nat.add_zero] using add
  have candidateBound := pack_lt corrected.1
  rw [addWords_length _ _ _ compatible, diffSize] at candidateBound
  have domain : modulus * modulus < wordRadix ^ 12 := by decide +kernel
  change pack corrected.1 = _
  cases b : diff.2
  · have enough : pack ys ≤ pack xs := Nat.le_of_not_gt (by
      intro bad
      simp [b, bad] at borrow)
    rw [if_pos enough]
    simp only [b, Bool.false_eq_true, if_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at subEq addEq
    cases c : corrected.2 <;>
      simp only [c, Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at addEq <;>
      omega
  · have short : pack xs < pack ys := by
      by_contra h
      simp [b, h] at borrow
    rw [if_neg (Nat.not_le.mpr short)]
    simp only [b, if_true, Bool.toNat_true, Nat.mul_one] at subEq addEq
    cases c : corrected.2 <;>
      simp only [c, Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at addEq <;>
      omega

end Crypto.BlsFp2Mul
