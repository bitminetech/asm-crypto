import Proofs.P256PublicKey.GeneratorBridge
import Proofs.P256PointAdd.NoRoots
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Crypto.P256.ECDH
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

open EthLib.Cryptography
open EthLib.Cryptography.Secp256r1 (Fp Fn)
open Crypto.P256.PointMul (curve toGroup)

private abbrev K := ZMod Fp.modulus

private def compress : curve.Point → Option (K × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem compress_injective : Function.Injective compress := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨x',y',h'⟩) same
  · rfl
  · cases same
  · cases same
  simp only [compress, Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl,hs⟩ := same
  have hh : y*y = y'*y' :=
    ((ShortWeierstrass.equation_iff x y).mp h.1).trans
      ((ShortWeierstrass.equation_iff x y').mp h'.1).symm
  rw [← sq, ← sq] at hh
  have he : y = y' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with e | e
    · exact e
    rw [e, neg_neg] at hs
    apply ZMod.val_injective
    rw [e]
    by_cases hy : (-y').val ≤ y'.val
    · exact Nat.le_antisymm hy (of_decide_eq_true (hs.symm.trans (decide_eq_true hy)))
    · have hlt := Nat.lt_of_not_le hy
      have hp := of_decide_eq_true (hs.trans (decide_eq_true hlt.le))
      exact (hy hp).elim
  subst y'
  rfl

private theorem no_two (q : curve.Point) (twice : 2 • q = 0) : q = 0 := by
  rw [two_nsmul] at twice
  have self : q = -q := eq_neg_of_add_eq_zero_left twice
  cases q with
  | zero => rfl
  | some x y h =>
    have he : y = -y := by
      rw [WeierstrassCurve.Affine.Point.neg_some] at self
      have e := (WeierstrassCurve.Affine.Point.some.inj self).2
      simpa [curve, ShortWeierstrass.curve, WeierstrassCurve.Affine.negY] using e
    have hy : y = 0 := by
      have two : (2 : K) ≠ 0 := by decide +kernel
      have hz : (2 : K)*y = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr he
      exact (mul_eq_zero.mp hz).resolve_left two
    have hx := (ShortWeierstrass.equation_iff x y).mp h.1
    rw [hy, zero_mul] at hx
    exact (Secp256r1.cubic_ne_zero x hx.symm).elim

private theorem bound_size (p : Nat) [NeZero p] : Fintype.card (Option (ZMod p × Bool)) = p*2+1 := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, ZMod.card]

/-- The generator fixes a prime divisor of the group size. Compression
bounds the size below three times this divisor. The curve cubic has no
root, so Cauchy's theorem excludes the only other positive multiple. -/
theorem group_cardinality : Nat.card curve.Point = Fn.modulus := by
  classical
  letI := Fintype.ofInjective _ compress_injective
  rw [Nat.card_eq_fintype_card]
  have bound := Fintype.card_le_of_injective _ compress_injective
  rw [bound_size Fp.modulus] at bound
  have div : addOrderOf (toGroup PublicKey.generator) ∣ Fintype.card curve.Point := addOrderOf_dvd_card
  rw [PublicKey.group_generator_addOrder] at div
  have pos : 0 < Fintype.card curve.Point := Fintype.card_pos
  have lt : Fintype.card curve.Point < Fn.modulus * 3 :=
    lt_of_le_of_lt bound (by decide +kernel)
  obtain ⟨m,hm⟩ := div
  have mlt : m < 3 := Nat.lt_of_mul_lt_mul_left (hm ▸ lt)
  have casesM : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases casesM with rfl | rfl | rfl
  · rw [hm, Nat.mul_zero] at pos
    omega
  · exact hm.trans (Nat.mul_one _)
  · have hd : 2 ∣ Fintype.card curve.Point := ⟨Fn.modulus, hm.trans (Nat.mul_comm _ _)⟩
    obtain ⟨q,hq⟩ := exists_prime_addOrderOf_dvd_card 2 hd
    have h2 : 2 • q = 0 := hq ▸ addOrderOf_nsmul_eq_zero q
    rw [no_two q h2, addOrderOf_zero] at hq
    contradiction

theorem valid_scalar_ne_zero (q : curve.Point) (finite : q ≠ 0) (d : Nat)
    (valid : 0 < d ∧ d < Fn.modulus) : d • q ≠ 0 := by
  have div := addOrderOf_dvd_natCard q
  rw [group_cardinality] at div
  have h := addOrderOf_eq_prime (addOrderOf_dvd_iff_nsmul_eq_zero.mp div) finite
  intro zero
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
  rw [h] at dvd
  exact Nat.not_dvd_of_pos_of_lt valid.1 valid.2 dvd

end Crypto.P256.ECDH
