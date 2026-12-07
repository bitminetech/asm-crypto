import Reference.P256PointAffine
import Proofs.P256PointAffine.Prime
import Reference.P256ModPow
import EthLib.Cryptography.Proofs.Inverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Reference.P256ModMul
import Mathlib.Data.Int.ModEq

namespace Crypto.P256.PointAffine

open Crypto.P256.ModMul (radix referenceValue)
open EthLib.Cryptography.Secp256r1 (Montgomery)
open EthLib.Cryptography.Word64 (rawOfNat_val value)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reduced_mul {r p a b t m : Nat} {inverse : Int}
    (positive : p ≠ 0)
    (rows : r * t = a * b + m * p)
    (unit : (r : Int) * inverse ≡ 1 [ZMOD (p : Int)]) :
    t % p = (((a : Int) * (b : Int) * inverse) % (p : Int)).toNat := by
  have accum : (r : Int) * (t : Int) = (a : Int) * (b : Int) + (m : Int) * p := by
    exact_mod_cast rows
  have redc : (r : Int) * (t : Int) ≡ (a : Int) * (b : Int) [ZMOD (p : Int)] := by
    rw [accum, Int.add_mul_modulus_modEq_iff]
  have rem : (t : Int) ≡ (a : Int) * (b : Int) * inverse [ZMOD (p : Int)] := calc
    (t : Int) ≡ ((r : Int) * inverse) * (t : Int) [ZMOD (p : Int)] := by
      simpa only [one_mul] using (unit.mul_right (t : Int)).symm
    _ = ((r : Int) * (t : Int)) * inverse := by ac_rfl
    _ ≡ _ [ZMOD (p : Int)] := redc.mul_right inverse
  apply Int.ofNat_inj.mp
  have positiveInt : (p : Int) ≠ 0 := by exact_mod_cast positive
  rw [Int.natCast_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ positiveInt)]
  exact rem

private theorem radix_unit : (radix : Int) * radix.gcdA prime ≡ 1 [ZMOD (prime : Int)] := by
  decide +kernel

@[simp] theorem mul_residue (x y : Montgomery) :
    (Montgomery.mul x y).raw.val = referenceValue prime x.raw.val y.raw.val := by
  obtain ⟨bound, m, eq⟩ := Montgomery.mulAcc_spec x.raw y.raw x.lt
  have primeNonzero : prime ≠ 0 := by decide +kernel
  have reduced := reduced_mul primeNonzero eq radix_unit
  have unfolded := congrArg (fun z : Montgomery => z.raw.val)
    (EthLib.Cryptography.Secp256r1.Montgomery.mul.eq_def x y)
  dsimp only at unfolded
  exact unfolded.trans ((Montgomery.reduceOnce_val _ bound).trans reduced)

open EthLib.Cryptography.Secp256r1 (Fp)
open EthLib.Cryptography.Word64 (rawToNat_eq)
open Crypto.P256.ModPow (decodeMont encodeMont)

def exponent : Nat := prime - 2

private theorem positive : 0 < prime := by decide +kernel
private theorem radix_pos : (radix : ZMod prime) * (radix.gcdA prime : ZMod prime) = 1 := by
  decide +kernel

theorem residue_bounded (a b : Nat) : referenceValue prime a b < prime := by
  unfold referenceValue
  have hp : 0 < (prime : Int) := by exact_mod_cast positive
  have upper := Int.emod_lt_of_pos ((a : Int) * (b : Int) * radix.gcdA prime) hp
  have lower := Int.emod_nonneg ((a : Int) * (b : Int) * radix.gcdA prime) (ne_of_gt hp)
  exact Int.ofNat_lt.mp (by simpa only [Int.toNat_of_nonneg lower] using upper)

private theorem residue_cast (a b : Nat) :
    (referenceValue prime a b : ZMod prime) =
      (a : ZMod prime) * (b : ZMod prime) * (radix.gcdA prime : ZMod prime) := by
  let n : Int := (a : Int) * (b : Int) * radix.gcdA prime
  have pos : (prime : Int) ≠ 0 := by exact_mod_cast (ne_of_gt positive : prime ≠ 0)
  have nonneg := Int.emod_nonneg n pos
  change ((n % (prime : Int)).toNat : ZMod prime) = _
  rw [← Int.cast_natCast (R := ZMod prime) ((n % (prime : Int)).toNat),
    Int.toNat_of_nonneg nonneg, ZMod.intCast_mod]
  unfold n
  simp only [Int.cast_mul, Int.cast_natCast]

@[simp] theorem decode_residue (x : Montgomery) : (Montgomery.toFin x).val = decodeMont prime x.raw.val := by
  change EthLib.Cryptography.Word64.rawToNat
      (Montgomery.mul x EthLib.Cryptography.Word64.Montgomery.rawOne).raw =
    referenceValue prime x.raw.val 1
  rw [rawToNat_eq, mul_residue]
  rfl

private theorem inverse_power (a : ZMod prime) : a ^ exponent = a⁻¹ := by
  by_cases h : a = 0
  · subst a
    rw [zero_pow (by decide : exponent ≠ 0), inv_zero]
  · apply mul_left_cancel₀ h
    rw [mul_inv_cancel₀ h, ← pow_succ']
    have e : exponent + 1 = Fintype.card (ZMod prime) - 1 := by
      rw [ZMod.card]
      decide +kernel
    rw [e]
    exact FiniteField.pow_card_sub_one_eq_one a h

private theorem inverse_residue (x : Montgomery) :
    (Crypto.P256.ModPow.referenceValue prime x.raw.val exponent : ZMod prime) =
      ((Fp.inv (Montgomery.toFin x)).val : ZMod prime) * (radix : ZMod prime) := by
  unfold Crypto.P256.ModPow.referenceValue encodeMont
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ← decode_residue, inverse_power]
  rw [Fp.inv, EthLib.Cryptography.Fin.inverse_val]

private theorem finish_coordinate (x z : Montgomery) :
    referenceValue prime
        (referenceValue prime x.raw.val (Crypto.P256.ModPow.referenceValue prime z.raw.val exponent)) 1 =
      (Montgomery.toFin x * Fp.inv (Montgomery.toFin z)).val := by
  let inverse := Crypto.P256.ModPow.referenceValue prime z.raw.val exponent
  let plain := referenceValue prime (referenceValue prime x.raw.val inverse) 1
  have cast : (plain : ZMod prime) =
      ((Montgomery.toFin x).val : ZMod prime) * ((Fp.inv (Montgomery.toFin z)).val : ZMod prime) := by
    unfold plain inverse
    rw [decode_residue]
    unfold decodeMont
    rw [residue_cast, residue_cast, residue_cast, inverse_residue]
    push_cast
    calc
      _ = (x.raw.val : ZMod prime) * (radix.gcdA prime : ZMod prime) *
          ((Fp.inv (Montgomery.toFin z)).val : ZMod prime) *
          ((radix : ZMod prime) * (radix.gcdA prime : ZMod prime)) := by ring
      _ = _ := by rw [radix_pos, mul_one]; ring
  have result := congrArg ZMod.val cast
  rw [ZMod.val_natCast_of_lt (residue_bounded _ _), ← Nat.cast_mul, ZMod.val_natCast] at result
  exact result

/-- One modular power followed by the four Montgomery multiplications in the
    linked affine routine produces the ordinary EthLib affine coordinates. -/
theorem scheduled_reference (p : Point) :
    let inverse := Crypto.P256.ModPow.referenceValue prime p.z.raw.val exponent
    (referenceValue prime (referenceValue prime p.x.raw.val inverse) 1,
      referenceValue prime (referenceValue prime p.y.raw.val inverse) 1) = reference p := by
  exact Prod.ext (finish_coordinate p.x p.z) (finish_coordinate p.y p.z)

end Crypto.P256.PointAffine
