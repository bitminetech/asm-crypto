import Reference.Secp256k1PointAffine
import Reference.P256ModPow
import EthLib.Cryptography.Proofs.Secp256k1.Field
import Mathlib.Tactic.Ring

namespace Crypto.Secp256k1.PointAffine

open Crypto.P256.ModMul (radix referenceValue)
open Crypto.P256.ModPow (encodeMont decodeMont)
open EthLib.Cryptography.Secp256k1 (Fp)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

private theorem finish_coordinate (x z : Montgomery) :
    let inverse := Crypto.P256.ModPow.referenceValue prime z.raw.val exponent
    referenceValue prime x.raw.val (referenceValue prime inverse 1) =
      ((⟨x.raw.val, x.lt⟩ : Fp) * EthLib.Cryptography.Fin.inverse (⟨z.raw.val, z.lt⟩ : Fp)).val := by
  have unit := radix_pos
  have hinv : (radix.gcdA prime : ZMod prime)⁻¹ = (radix : ZMod prime) :=
    inv_eq_of_mul_eq_one_left unit
  let inverse := Crypto.P256.ModPow.referenceValue prime z.raw.val exponent
  let plain := referenceValue prime x.raw.val (referenceValue prime inverse 1)
  have cast : (plain : ZMod prime) =
      (x.raw.val : ZMod prime) *
        ((EthLib.Cryptography.Fin.inverse (⟨z.raw.val, z.lt⟩ : Fp)).val : ZMod prime) := by
    unfold plain inverse Crypto.P256.ModPow.referenceValue encodeMont decodeMont
    rw [residue_cast, residue_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
      residue_cast, inverse_power, EthLib.Cryptography.Fin.inverse_val]
    simp only [Nat.cast_one, mul_one, mul_inv_rev, hinv]
    calc
      _ = (x.raw.val : ZMod prime) * (z.raw.val : ZMod prime)⁻¹ *
          ((radix : ZMod prime) * (radix.gcdA prime : ZMod prime)) ^ 2 := by ring
      _ = _ := by rw [unit, one_pow, mul_one]
  have result := congrArg ZMod.val cast
  rw [ZMod.val_natCast_of_lt (residue_bounded _ _), ← Nat.cast_mul, ZMod.val_natCast] at result
  exact result

/-- The power call and the three disjoint Montgomery products implement
    homogeneous division, including the zero-denominator case. -/
theorem scheduled_reference (p : Point) :
    let inverse := Crypto.P256.ModPow.referenceValue prime p.z.raw.val exponent
    let decoded := referenceValue prime inverse 1
    (referenceValue prime p.x.raw.val decoded, referenceValue prime p.y.raw.val decoded) = reference p := by
  exact Prod.ext (finish_coordinate p.x p.z) (finish_coordinate p.y p.z)

end Crypto.Secp256k1.PointAffine
