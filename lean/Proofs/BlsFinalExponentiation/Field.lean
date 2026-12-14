import Proofs.BlsFp12CyclotomicSquare.SixthRoot
import EthLib.Cryptography.Bls.Pairing

/- Field-only port of the pinned EthLib TwistFrobenius and FinalExponentiation
   proofs (784bccaf1632af158cbe8fd7c056137cfd6c47b8, CC0-1.0).
   The curve maps are unnecessary. The half-power uses the checked sixth root. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace EthLib.Cryptography.Bls
namespace FinalPower
/-! ## Finite-field cardinalities across the `Fp -> Fp2 -> Fp6 -> Fp12` tower -/

-- The exposed finite-type instances reduce through these coordinate equivalences.
def fp2Equiv : Fp2 ≃ Fp × Fp where
  toFun a := (a.c0, a.c1)
  invFun a := ⟨a.1, a.2⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

def fp6Equiv : Fp6 ≃ Fp2 × Fp2 × Fp2 where
  toFun a := (a.c0, a.c1, a.c2)
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv a := by cases a; rfl
  right_inv a := by rcases a with ⟨a, b, c⟩; rfl

def fp12Equiv : Fp12 ≃ Fp6 × Fp6 where
  toFun a := (a.c0, a.c1)
  invFun a := ⟨a.1, a.2⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) fp2Equiv.symm

noncomputable instance instFintypeFp6 : Fintype Fp6 :=
  Fintype.ofEquiv (Fp2 × Fp2 × Fp2) fp6Equiv.symm

noncomputable instance instFintypeFp12 : Fintype Fp12 :=
  Fintype.ofEquiv (Fp6 × Fp6) fp12Equiv.symm

/-- `Fp2` has `p^2` elements because it is a pair of `Fp` coordinates. -/
theorem card_fp2 : Fintype.card Fp2 = Fp.modulus ^ 2 := by
  rw [Fintype.card_congr fp2Equiv, Fintype.card_prod, Fp.card_eq]
  exact (pow_two _).symm

/-- `Fp6` has `p^6` elements because it is a triple of `Fp2` coordinates. -/
theorem card_fp6 : Fintype.card Fp6 = Fp.modulus ^ 6 := by
  rw [Fintype.card_congr fp6Equiv, Fintype.card_prod, Fintype.card_prod, card_fp2]
  ring

/-- `Fp12` has `p^12` elements because it is a pair of `Fp6` coordinates. -/
theorem card_fp12 : Fintype.card Fp12 = Fp.modulus ^ 12 := by
  rw [Fintype.card_congr fp12Equiv, Fintype.card_prod, card_fp6]
  ring

/-! ## Tower field inclusions and untwist constants -/

/-- Constant inclusion from `ZMod Fp.modulus` into `Fp2`. -/
def fpToFp2 : ZMod Fp.modulus →+* Fp2 where
  toFun a := Fp2.ofFp (Fp.toZMod.symm a)
  map_zero' := by
    apply Fp2.ext <;> apply Fp.toZMod.injective <;>
      simp only [Fp2.ofFp_c0, Fp2.ofFp_c1, Fp2.zero_c0, Fp2.zero_c1, RingEquiv.apply_symm_apply,
        Fp.toZMod_zero]
  map_one' := by
    apply Fp2.ext <;> apply Fp.toZMod.injective <;>
      simp only [Fp2.ofFp_c0, Fp2.ofFp_c1, Fp2.one_c0, Fp2.one_c1, RingEquiv.apply_symm_apply,
        Fp.toZMod_one, Fp.toZMod_zero]
  map_add' a b := by
    rw [map_add]
    apply Fp2.ext <;> apply Fp.toZMod.injective <;>
      simp only [Fp2.add_c0, Fp2.add_c1, Fp2.ofFp_c0, Fp2.ofFp_c1]
    push_toZMod
    ring
  map_mul' a b := by
    rw [map_mul]
    apply Fp2.ext <;> apply Fp.toZMod.injective <;>
      simp only [Fp2.mul_c0, Fp2.mul_c1, Fp2.ofFp_c0, Fp2.ofFp_c1] <;> push_toZMod <;> ring

@[simp] theorem fpToFp2_apply (a : Fp) : fpToFp2 (Fp.toZMod a) = Fp2.ofFp a := by
  show Fp2.ofFp (Fp.toZMod.symm (Fp.toZMod a)) = _
  rw [RingEquiv.symm_apply_apply]

/-- Constant inclusion from `Fp2` into `Fp6`. -/
def fp2ToFp6 : Fp2 →+* Fp6 where
  toFun := Fp6.ofFp2
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by apply Fp6.ext <;> simp
  map_mul' a b := by apply Fp6.ext <;> simp [Fp2.mulByOnePlusI_eq]

@[simp] theorem fp2ToFp6_apply (a : Fp2) : fp2ToFp6 a = Fp6.ofFp2 a := rfl

/-- Constant inclusion from `Fp6` into `Fp12`. -/
def fp6ToFp12 : Fp6 →+* Fp12 where
  toFun a := ⟨a, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by apply Fp12.ext <;> simp
  map_mul' a b := by apply Fp12.ext <;> simp [Fp6.mulByV_eq]

@[simp] theorem fp6ToFp12_apply (a : Fp6) : fp6ToFp12 a = ⟨a, 0⟩ := rfl

/-- Composite ring homomorphism from `Fp2` into `Fp12`. -/
def fp2ToFp12 : Fp2 →+* Fp12 := fp6ToFp12.comp fp2ToFp6

/-- Composite ring homomorphism from `ZMod Fp.modulus` into `Fp12`. -/
def fpToFp12 : ZMod Fp.modulus →+* Fp12 := fp2ToFp12.comp fpToFp2

@[simp] theorem fpToFp12_apply (a : Fp) :
    fpToFp12 (Fp.toZMod a) = ⟨Fp6.ofFp2 (Fp2.ofFp a), Fp6.zero⟩ := by
  show fp2ToFp12 (fpToFp2 (Fp.toZMod a)) = _
  rw [fpToFp2_apply]
  rfl

@[simp] theorem fp2ToFp12_apply (a : Fp2) :
    fp2ToFp12 a = ⟨Fp6.ofFp2 a, Fp6.zero⟩ := rfl

/-- Generator `w` of `Fp12 = Fp6[w] / (w^2 - v)`. -/
def w : Fp12 := ⟨0, 1⟩

theorem w_ne_zero : w ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Fp12.c1 h)

theorem v_cubed : Fp6.v ^ 3 = fp2ToFp6 Fp2.xi := by
  apply Fp6.ext <;> simp [pow_succ, Fp2.mulByOnePlusI_eq]

theorem w_squared : w ^ 2 = fp6ToFp12 Fp6.v := by
  apply Fp12.ext <;> simp [pow_two, w, Fp6.mulByV_eq]

theorem w_sixth : w ^ 6 = fp2ToFp12 Fp2.xi := by
  rw [show 6 = 2 * 3 by decide, pow_mul, w_squared, ← map_pow, v_cubed]
  rfl
/-- `p`-power Frobenius ring endomorphism on `Fp12`. -/
noncomputable def primeFrobenius : Fp12 →+* Fp12 := by
  let _ : Algebra (ZMod Fp.modulus) Fp12 := fpToFp12.toAlgebra
  exact (FiniteField.frobeniusAlgHom (ZMod Fp.modulus) Fp12).toRingHom

theorem primeFrobenius_apply (a : Fp12) : primeFrobenius a = a ^ Fp.modulus := by
  change a ^ Fintype.card (ZMod Fp.modulus) = _
  rw [ZMod.card]

/-- `p`-power Frobenius ring endomorphism on `Fp2`. -/
noncomputable def primeFrobenius2 : Fp2 →+* Fp2 := by
  let _ : Algebra (ZMod Fp.modulus) Fp2 := fpToFp2.toAlgebra
  exact (FiniteField.frobeniusAlgHom (ZMod Fp.modulus) Fp2).toRingHom

theorem primeFrobenius2_apply (a : Fp2) : primeFrobenius2 a = a ^ Fp.modulus := by
  change a ^ Fintype.card (ZMod Fp.modulus) = _
  rw [ZMod.card]

/-- Because `p = 3 mod 4`, `i^p = -i` and the `p`-power map on `Fp2` is conjugation. -/
theorem fp2_pow_p_eq_conjugate (a : Fp2) : a ^ Fp.modulus = a.conjugate := by
  have hi4 : (Fp2.i : Fp2) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, pow_two (Fp2.i : Fp2), Fp2.i_sq, neg_one_sq]
  have hi3 : (Fp2.i : Fp2) ^ 3 = -Fp2.i := by
    rw [pow_succ, pow_two, Fp2.i_sq, neg_one_mul]
  have hip : primeFrobenius2 Fp2.i = -Fp2.i := by
    rw [primeFrobenius2_apply,
      show Fp.modulus = 4 * ((Fp.modulus - 3) / 4) + 3 by decide,
      pow_add, pow_mul, hi4, one_pow, one_mul, hi3]
  have hf (b : ZMod Fp.modulus) : primeFrobenius2 (fpToFp2 b) = fpToFp2 b := by
    rw [primeFrobenius2_apply, ← map_pow, ZMod.pow_card]
  have hd : a = fpToFp2 (Fp.toZMod a.c0) + fpToFp2 (Fp.toZMod a.c1) * Fp2.i := by
    rw [fpToFp2_apply, fpToFp2_apply]
    apply Fp2.ext <;> apply Fp.toZMod.injective <;>
      simp only [Fp2.add_c0, Fp2.add_c1, Fp2.mul_c0, Fp2.mul_c1, Fp2.ofFp_c0, Fp2.ofFp_c1,
        Fp2.i_c0, Fp2.i_c1] <;> push_toZMod <;> ring
  rw [← primeFrobenius2_apply]
  conv_lhs => rw [hd, map_add, map_mul, hf, hf, hip, fpToFp2_apply, fpToFp2_apply]
  apply Fp2.ext <;> apply Fp.toZMod.injective <;>
    simp only [Fp2.add_c0, Fp2.add_c1, Fp2.mul_c0, Fp2.mul_c1, Fp2.ofFp_c0, Fp2.ofFp_c1,
      Fp2.neg_c0, Fp2.neg_c1, Fp2.i_c0, Fp2.i_c1, Fp2.conjugate_c0, Fp2.conjugate_c1] <;>
    push_toZMod <;> ring

theorem primeFrobenius_fp2 (a : Fp2) :
    primeFrobenius (fp2ToFp12 a) = fp2ToFp12 a.conjugate := by
  rw [primeFrobenius_apply, ← map_pow, fp2_pow_p_eq_conjugate]
end FinalPower
open FinalPower
namespace Fp12

/-- An element is the sum of its six `Fp2` coefficients times the powers of `w`. -/
theorem eq_sum (a : Fp12) :
    a = fp2ToFp12 a.c0.c0 + fp2ToFp12 a.c1.c0 * w + fp2ToFp12 a.c0.c1 * w ^ 2 +
      fp2ToFp12 a.c1.c1 * w ^ 3 + fp2ToFp12 a.c0.c2 * w ^ 4 + fp2ToFp12 a.c1.c2 * w ^ 5 := by
  have hw2 : w ^ 2 = ⟨Fp6.v, 0⟩ := w_squared
  have hw3 : w ^ 3 = ⟨0, Fp6.v⟩ := by rw [pow_succ, hw2]; apply Fp12.ext <;> simp [w]
  have hw4 : w ^ 4 = ⟨Fp6.v * Fp6.v, 0⟩ := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, hw2, pow_two]; apply Fp12.ext <;> simp
  have hw5 : w ^ 5 = ⟨0, Fp6.v * Fp6.v⟩ := by
    rw [pow_succ, hw4]; apply Fp12.ext <;> simp [w, Fp6.mulByV_eq]
  rw [hw2, hw3, hw4, hw5]
  apply Fp12.ext <;> apply Fp6.ext <;>
    simp [w, Fp6.mulByV_eq, Fp2.mulByOnePlusI_eq]

private theorem frobeniusCoeff_eq : frobeniusCoeff = Fp2.xi ^ ((Fp.modulus - 1) / 6) := by
  unfold frobeniusCoeff
  rw [Fp2.powNat_eq_pow]
  rfl

/-- `w^p = γ w`, since `w^6 = ξ`. -/
private theorem primeFrobenius_w : primeFrobenius w = fp2ToFp12 frobeniusCoeff * w := by
  rw [primeFrobenius_apply, show Fp.modulus = 6 * ((Fp.modulus - 1) / 6) + 1 by decide,
    pow_succ, pow_mul, w_sixth, ← map_pow, frobeniusCoeff_eq]

/-- The Frobenius map is the `p`-th power. -/
theorem frobenius_eq_pow (a : Fp12) : a.frobenius = a ^ Fp.modulus := by
  rw [← primeFrobenius_apply]
  conv_rhs => rw [eq_sum a]
  rw [eq_sum a.frobenius]
  simp only [_root_.map_add, _root_.map_mul, map_pow, primeFrobenius_fp2, primeFrobenius_w,
    frobenius]
  ring

/-- `ξ` is not a square in `Fp2`, so by Euler's criterion this power is `-1`.

The kernel computes it. -/
theorem xi_pow_half : Fp2.xi ^ ((Fp.modulus ^ 2 - 1) / 2) = -1 := by
  open Crypto.BlsFp12CyclotomicSquare in
  have h := sixth_root_primitive
  rw [show (Fp.modulus ^ 2 - 1) / 2 = (Fp.modulus ^ 2 - 1) / 6 * 3 by decide,
      pow_mul, ← Crypto.BlsFp12CyclotomicSquare.sixth_root_def]
  linear_combination (Crypto.BlsFp12CyclotomicSquare.sixthRoot + 1) * h

/-- `w^(p^6) = -w`. -/
theorem w_pow_p6 : w ^ (Fp.modulus ^ 6) = -w := by
  rw [show Fp.modulus ^ 6 = 6 * ((Fp.modulus ^ 2 - 1) / 2 *
      (2 * ((Fp.modulus ^ 4 + Fp.modulus ^ 2 - 2) / 6) + 1)) + 1 by decide,
    pow_succ, pow_mul, w_sixth, ← map_pow, pow_mul, xi_pow_half, pow_succ, pow_mul, neg_one_sq,
    one_pow, one_mul, _root_.map_neg, _root_.map_one, neg_one_mul]

/-- The `p^6`-th power, a ring map. -/
private noncomputable def frobenius6 : Fp12 →+* Fp12 := primeFrobenius ^ 6

theorem frobenius6_apply (a : Fp12) : frobenius6 a = a ^ (Fp.modulus ^ 6) := by
  have h (n : Nat) (b : Fp12) : (⇑primeFrobenius)^[n] b = b ^ (Fp.modulus ^ n) := by
    induction n generalizing b with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, primeFrobenius_apply, ← pow_mul, pow_succ]
  rw [frobenius6, RingHom.coe_pow, h]

/-- The conjugate is the `p^6`-th power. -/
theorem conjugate_eq_pow (a : Fp12) : a.conjugate = a ^ (Fp.modulus ^ 6) := by
  have hfix (x : Fp2) : frobenius6 (fp2ToFp12 x) = fp2ToFp12 x := by
    rw [frobenius6_apply, ← map_pow, show Fp.modulus ^ 6 = (Fp.modulus ^ 2) ^ 3 by ring,
      ← card_fp2, FiniteField.pow_card_pow]
  have hw : frobenius6 w = -w := by rw [frobenius6_apply, w_pow_p6]
  rw [← frobenius6_apply]
  conv_rhs => rw [eq_sum a]
  rw [eq_sum a.conjugate]
  simp only [_root_.map_add, _root_.map_mul, map_pow, hfix, hw, conjugate_c0, conjugate_c1,
    Fp6.neg_c0, Fp6.neg_c1, Fp6.neg_c2, _root_.map_neg]
  ring


/-- In a finite field the inverse is the power by the order minus two. -/
theorem inverse_eq_pow (f : Fp12) : f.inverse = f ^ (Fp.modulus ^ 12 - 2) := by
  by_cases hf : f = 0
  · rw [hf, inverse_zero, zero_pow (by decide)]
  · have h1 : f ^ (Fp.modulus ^ 12 - 2) * f = 1 := by
      rw [← pow_succ, show Fp.modulus ^ 12 - 2 + 1 = Fintype.card Fp12 - 1 by
        rw [card_fp12]; decide]
      exact FiniteField.pow_card_sub_one_eq_one f hf
    exact (eq_inv_of_mul_eq_one_left h1).symm

/-- Two positive exponents that agree modulo `p^12 - 1` give the same power. -/
theorem pow_eq_pow_of_mod {f : Fp12} {m n : Nat} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m % (Fp.modulus ^ 12 - 1) = n % (Fp.modulus ^ 12 - 1)) : f ^ m = f ^ n := by
  by_cases hf : f = 0
  · rw [hf, zero_pow hm, zero_pow hn]
  · have h1 : f ^ (Fp.modulus ^ 12 - 1) = 1 := by
      rw [← card_fp12]
      exact FiniteField.pow_card_sub_one_eq_one f hf
    rw [← Nat.div_add_mod m (Fp.modulus ^ 12 - 1), ← Nat.div_add_mod n (Fp.modulus ^ 12 - 1),
      pow_add, pow_add, pow_mul, pow_mul, h1, one_pow, one_pow, h]


/-- The easy part satisfies the cyclotomic relation, including when its input is zero. -/
theorem easy_part_cyclotomic_relation (f : Fp12) :
    let t := f.conjugate * f.inverse
    let m := t.frobenius.frobenius * t
    m ^ (Fp.modulus ^ 4) * m = m ^ (Fp.modulus ^ 2) := by
  dsimp only
  simp only [inverse_eq_pow, conjugate_eq_pow, frobenius_eq_pow, ← pow_mul, ← pow_add]
  exact pow_eq_pow_of_mod (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Fp12
end EthLib.Cryptography.Bls
