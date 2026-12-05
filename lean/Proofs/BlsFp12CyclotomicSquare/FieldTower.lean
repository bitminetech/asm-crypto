import Reference.BlsFp12CyclotomicSquare
import Proofs.BlsFp12CyclotomicSquare.CubicIdentity
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare

open EthLib.Cryptography.Bls (Fp Fp2 Fp6 Fp12)

def liftFp : Fp →+* Fp2 where
  toFun a := ⟨a, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by apply Fp2.ext <;> simp
  map_mul' a b := by apply Fp2.ext <;> simp

def liftFp2 : Fp2 →+* Fp12 where
  toFun a := ⟨Fp6.ofFp2 a, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by apply Fp12.ext <;> apply Fp6.ext <;> simp
  map_mul' a b := by apply Fp12.ext <;> apply Fp6.ext <;> simp [Fp6.mulByV]

theorem liftFp_injective : Function.Injective liftFp :=
  fun _ _ h => congrArg (fun a : Fp2 => a.c0) h

theorem liftFp2_injective : Function.Injective liftFp2 :=
  fun _ _ h => congrArg (fun a : Fp12 => a.c0.c0) h

scoped instance : CharP Fp Fp.modulus :=
  charP_of_injective_ringHom (f := Fp.toZMod.symm.toRingHom) Fp.toZMod.symm.injective Fp.modulus

scoped instance : CharP Fp2 Fp.modulus :=
  charP_of_injective_ringHom liftFp_injective Fp.modulus

scoped instance : CharP Fp12 Fp.modulus :=
  charP_of_injective_ringHom liftFp2_injective Fp.modulus

scoped instance : NeZero Fp.modulus := ⟨Fp.modulus_prime.ne_zero⟩

abbrev q := Fp.modulus ^ 2

private noncomputable def fp2Coordinates : Fp2 ≃ Fp × Fp where
  toFun a := (a.c0, a.c1)
  invFun a := ⟨a.1, a.2⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

noncomputable local instance : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) fp2Coordinates.symm

theorem fp2_pow_q (a : Fp2) : a ^ q = a := by
  have card : Fintype.card Fp2 = q := by
    rw [Fintype.card_congr fp2Coordinates, Fintype.card_prod, Fp.card_eq]
    change Fp.modulus * Fp.modulus = Fp.modulus ^ 2
    rw [pow_two]
  rw [← card]
  exact FiniteField.pow_card a

end Crypto.BlsFp12CyclotomicSquare
