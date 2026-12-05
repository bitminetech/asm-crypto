import Proofs.BlsFp12CyclotomicSquare.FieldTower

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare

open scoped Crypto.BlsFp12CyclotomicSquare
open scoped EthLib.Cryptography.Bls.Fp
open EthLib.Cryptography.Bls (Fp Fp2 Fp6 Fp12)

private def unitI : Fp2 := ⟨0, 1⟩

private theorem unit_i_sq : unitI ^ 2 = -1 := by
  rw [pow_two]
  apply Fp2.ext <;> simp [unitI]

private theorem unit_i_pow_p : unitI ^ Fp.modulus = -unitI := by
  have exponent : Fp.modulus = 2 * (Fp.modulus / 2) + 1 := by decide +kernel
  have odd : Odd (Fp.modulus / 2) := by decide +kernel
  conv_lhs => rw [exponent]
  rw [pow_add, pow_mul, unit_i_sq, odd.neg_one_pow, pow_one, neg_one_mul]

private theorem xi_norm_power : Fp2.xi ^ (Fp.modulus + 1) = liftFp 2 := by
  have split : Fp2.xi = 1 + unitI := by
    apply Fp2.ext <;> simp [Fp2.xi, unitI]
  have square : unitI * unitI = -1 := by simpa only [pow_two] using unit_i_sq
  rw [pow_succ, split, add_pow_char, one_pow, unit_i_pow_p]
  calc
    (1 + -unitI) * (1 + unitI) = 1 - unitI * unitI := by ring
    _ = liftFp 2 := by rw [square, map_ofNat liftFp 2]; ring

private def sixthRootValue : Fp2 := Fp2.xi ^ ((q - 1) / 6)

private theorem two_pow_half_ne_one :
    (2 : Fp) ^ ((Fp.modulus - 1) / 2) ≠ 1 := by
  intro same
  have casted := congrArg Fp.toZMod same
  rw [map_pow, map_one, map_ofNat] at casted
  exact EthLib.Cryptography.PowMod.natCast_pow_div_ne_one Fp.modulus 2 2
    (by decide +kernel) casted

private theorem two_pow_third_ne_one :
    (2 : Fp) ^ ((Fp.modulus - 1) / 3) ≠ 1 := by
  intro same
  have casted := congrArg Fp.toZMod same
  rw [map_pow, map_one, map_ofNat] at casted
  exact EthLib.Cryptography.PowMod.natCast_pow_div_ne_one Fp.modulus 2 3
    (by decide +kernel) casted

private theorem two_pow_half : (2 : Fp) ^ ((Fp.modulus - 1) / 2) = -1 := by
  let x : Fp := 2 ^ ((Fp.modulus - 1) / 2)
  have square : x ^ 2 = 1 := by
    unfold x
    rw [← pow_mul, show ((Fp.modulus - 1) / 2) * 2 = Fp.modulus - 1 from (by decide +kernel)]
    apply Fp.toZMod.injective
    rw [map_pow, map_ofNat, map_one]
    exact ZMod.pow_card_sub_one_eq_one (by decide +kernel)
  have factored : (x - 1) * (x + 1) = 0 := by linear_combination square
  rcases mul_eq_zero.mp factored with h | h
  · exact (two_pow_half_ne_one (sub_eq_zero.mp h)).elim
  · exact eq_neg_of_add_eq_zero_left h

private theorem sixth_root_cube : sixthRootValue ^ 3 = -1 := by
  unfold sixthRootValue
  rw [← pow_mul,
    show ((q - 1) / 6) * 3 = (Fp.modulus + 1) * ((Fp.modulus - 1) / 2) from (by decide +kernel),
    pow_mul, xi_norm_power, ← map_pow, two_pow_half, map_neg, map_one]

private theorem sixth_root_square_ne_one : sixthRootValue ^ 2 ≠ 1 := by
  intro square
  unfold sixthRootValue at square
  rw [← pow_mul,
    show ((q - 1) / 6) * 2 = (Fp.modulus + 1) * ((Fp.modulus - 1) / 3) from (by decide +kernel),
    pow_mul, xi_norm_power, ← map_pow, ← map_one liftFp] at square
  exact two_pow_third_ne_one (liftFp_injective square)

private theorem sixth_root_value_primitive : sixthRootValue ^ 2 - sixthRootValue + 1 = 0 := by
  have factor : (sixthRootValue + 1) * (sixthRootValue ^ 2 - sixthRootValue + 1) = 0 := by
    linear_combination sixth_root_cube
  rcases mul_eq_zero.mp factor with h | h
  · have isNegOne : sixthRootValue = -1 := eq_neg_of_add_eq_zero_left h
    exact (sixth_root_square_ne_one (by rw [isNegOne]; ring)).elim
  · exact h

/-- The exact root and its identity are packaged together so applications of this
lemma do not reduce the large closed field power during definitional equality. -/
private opaque sixthRootWitness :
    {w : Fp2 // w = Fp2.xi ^ ((q - 1) / 6) ∧ w ^ 2 - w + 1 = 0} :=
  ⟨sixthRootValue, rfl, sixth_root_value_primitive⟩

abbrev sixthRoot := sixthRootWitness.val

theorem sixth_root_def : sixthRoot = Fp2.xi ^ ((q - 1) / 6) := sixthRootWitness.property.1

theorem sixth_root_primitive : sixthRoot ^ 2 - sixthRoot + 1 = 0 := sixthRootWitness.property.2

end Crypto.BlsFp12CyclotomicSquare
