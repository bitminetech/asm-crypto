import Proofs.BlsFp2Sqrt.Formula
import EthLib.Cryptography.Proofs.Bls.Fp2
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
namespace Crypto.BlsG2Uncompress

open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography.Bls.Fp (modulus)
open scoped EthLib.Cryptography.Bls.Fp

private theorem two_nz : (2 : Fp) ≠ 0 := by
  intro eq
  have h := congrArg Fp.toZMod eq
  rw [map_ofNat, map_zero] at h
  exact (by decide +kernel : (2 : ZMod modulus) ≠ 0) h

/-- Since p is 3 modulo 4, the fourth power of the candidate is the input squared. -/
theorem candidate_cases (a : Fp) :
    a.sqrtCandidate * a.sqrtCandidate = a ∨ a.sqrtCandidate * a.sqrtCandidate = -a := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← pow_two, ← pow_mul, ← BlsFp2Sqrt.power_eq, BlsFp2Sqrt.power, Fp.powNat_eq_pow, ← pow_mul]
  have exp : (modulus + 1) / 4 * (2 * 2) = modulus + 1 := by decide +kernel
  rw [exp, pow_succ, ← Fp.card_eq, FiniteField.pow_card, pow_two]

private theorem norm_root {a s : Fp} (h : (Fp.sqrt a).toOption = some s) : s*s = a := by
  simp only [Fp.sqrt] at h
  split at h
  · rename_i test
    cases h
    exact Fp.beq_iff.mp test
  · cases h

private theorem norm_delta (a b s : Fp) (hs : s*s = a*a + b*b) :
    let u := (a + s) * (Fp.ofNat 2).inverse
    4 * u * (u - a) = b*b := by
  dsimp only
  rw [Fp.inverse_eq_inv, Fp.ofNat_eq_natCast, Nat.cast_ofNat]
  have inv : (2 : Fp) * 2⁻¹ = 1 := mul_inv_cancel₀ two_nz
  have eq : (2 : Fp) * ((a + s) * 2⁻¹) = a + s := by rw [mul_left_comm, inv, mul_one]
  generalize (a + s) * (2 : Fp)⁻¹ = u at eq ⊢
  linear_combination hs + (2*u - a + s) * eq

private theorem nonreal {a b u r : Fp} (hb : b ≠ 0)
    (delta : 4 * u * (u - a) = b*b) (hr : r*r = u ∨ r*r = -u) :
    let d := b * (Fp.ofNat 2 * r).inverse
    r*d + d*r = b ∧ (r*r = u → r*r - d*d = a) ∧ (r*r ≠ u → d*d - r*r = a) := by
  have un : u ≠ 0 := by
    intro zero
    rw [zero, mul_zero, zero_mul] at delta
    exact mul_ne_zero hb hb delta.symm
  have rn : r ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at hr
    exact hr.elim (Ne.symm un) (Ne.symm (neg_ne_zero.mpr un))
  let d := b * (Fp.ofNat 2 * r).inverse
  have cross : 2 * r * d = b := by
    dsimp only [d]
    rw [Fp.inverse_eq_inv, Fp.ofNat_eq_natCast, Nat.cast_ofNat, mul_left_comm,
      mul_inv_cancel₀ (mul_ne_zero two_nz rn), mul_one]
  have sq : 4 * (r*r) * (d*d) = 4 * u * (u - a) := by
    rw [delta, ← cross]
    ring
  have hn : (4 : Fp) * u ≠ 0 := mul_ne_zero (by
    rw [show (4 : Fp) = 2 * 2 by ring]
    exact mul_ne_zero two_nz two_nz) un
  refine ⟨?_, ?_, ?_⟩
  · change r*d + d*r = b
    linear_combination cross
  · intro yes
    change r*r - d*d = a
    rw [yes] at sq ⊢
    apply mul_left_cancel₀ hn
    linear_combination -sq
  · intro no
    change d*d - r*r = a
    rw [hr.resolve_left no] at sq ⊢
    apply mul_left_cancel₀ hn
    linear_combination -sq

/-- An accepted extension-field root squares back to the exact argument. -/
theorem sqrt_square {a y : Fp2} (h : EthLib.Cryptography.Fp2.sqrt a = some y) :
    y * y = a := by
  have splitRoot := EthLib.Cryptography.Fp2.sqrt_eq_some_cases h
  simp only [Fp.baseField_isZero, Fp.baseField_beq, Fp.baseField_zero,
    Fp.baseField_sqrtCandidate, Fp.baseField_sqrt] at splitRoot
  rcases splitRoot with ⟨real, branches⟩ | ⟨imag, s, norm, branches⟩
  · have hz := Fp.isZero_iff.mp real
    rcases branches with ⟨yes, rfl⟩ | ⟨no, rfl⟩
    · apply Fp2.ext <;> simp only [Fp2.mul_c0, Fp2.mul_c1, Fp.beq_iff.mp yes,
        zero_mul, mul_zero, sub_zero, add_zero, hz]
    · have neg := (candidate_cases a.c0).resolve_left (fun h => Bool.noConfusion (no.symm.trans (Fp.beq_iff.mpr h)))
      apply Fp2.ext <;> simp only [Fp2.mul_c0, Fp2.mul_c1, neg, zero_mul,
        mul_zero, zero_sub, neg_neg, add_zero, hz]
  · have nz : a.c1 ≠ 0 := fun eq => Bool.noConfusion (imag.symm.trans (Fp.isZero_iff.mpr eq))
    let u := (a.c0 + s) * (Fp.ofNat 2).inverse
    obtain ⟨cross, pos, neg⟩ := nonreal nz (norm_delta a.c0 a.c1 s (norm_root norm)) (candidate_cases u)
    rcases branches with ⟨yes, rfl⟩ | ⟨no, rfl⟩
    · exact Fp2.ext (pos (Fp.beq_iff.mp yes)) cross
    · exact Fp2.ext (neg (fun eq => Bool.noConfusion (no.symm.trans (Fp.beq_iff.mpr eq))))
        ((add_comm _ _).trans cross)

#print axioms candidate_cases
#print axioms sqrt_square
end Crypto.BlsG2Uncompress
