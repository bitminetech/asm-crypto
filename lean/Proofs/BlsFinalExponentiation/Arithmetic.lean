import Proofs.BlsFinalExponentiation.Field
import Proofs.BlsFp12CyclotomicPow.Exponent
import Reference.BlsFinalExponentiation

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace Crypto.BlsFinalExponentiation

open EthLib.Cryptography.Bls (Fp Fp12 blsX finalExponentiation finalExpExponent)
open Crypto.BlsFp12CyclotomicPow (ValidBase subgroup_powers square_correct)

theorem valid_iff (a : Fp12) :
    ValidBase a ↔ a ^ (Fp.modulus ^ 4) * a = a ^ (Fp.modulus ^ 2) := by
  constructor
  · rintro (rfl | ha)
    · rw [zero_pow (by decide), zero_pow (by decide), zero_mul]
    unfold BlsFp12CyclotomicSquare.InSubgroup at ha
    rw [← pow_succ, show Fp.modulus ^ 4 + 1 =
      Fp.modulus ^ 2 + (Fp.modulus ^ 4 - Fp.modulus ^ 2 + 1) by decide +kernel,
      pow_add, ha, mul_one]
  intro h
  by_cases hz : a = 0
  · exact Or.inl hz
  right
  rw [← pow_succ, show Fp.modulus ^ 4 + 1 =
    Fp.modulus ^ 2 + (Fp.modulus ^ 4 - Fp.modulus ^ 2 + 1) by decide +kernel, pow_add] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hz) (h.trans (mul_one _).symm)

theorem valid_mul {a b : Fp12} (ha : ValidBase a) (hb : ValidBase b) : ValidBase (a * b) := by
  rw [valid_iff] at *
  rw [mul_pow, mul_pow, mul_mul_mul_comm, ha, hb]

theorem valid_frobenius {a : Fp12} (h : ValidBase a) : ValidBase a.frobenius := by
  rw [Fp12.frobenius_eq_pow]
  exact subgroup_powers _ h _

theorem valid_conjugate {a : Fp12} (h : ValidBase a) : ValidBase a.conjugate := by
  rw [Fp12.conjugate_eq_pow]
  exact subgroup_powers _ h _

theorem pow_eq {a : Fp12} (ha : ValidBase a) (e : Nat) :
    a.cyclotomicPow e = a ^ e := by
  induction e using Nat.strongRecOn generalizing a with
  | _ e ih =>
    rw [Fp12.cyclotomicPow]
    split
    · rename_i he
      subst he
      rw [pow_zero, Fp12.one_eq_one]
    · rename_i he
      rw [square_correct _ ha]
      rw [ih (e / 2) (by omega) (valid_mul ha ha)]
      by_cases h2 : e % 2 = 1
      · rw [if_pos h2, ← pow_two, ← pow_mul, ← pow_succ']
        congr 1
        omega
      · rw [if_neg h2, ← pow_two, ← pow_mul]
        congr 1
        omega

def easy (f : Fp12) : Fp12 :=
  let t := f.conjugate * f.inverse
  t.frobenius.frobenius * t

def stageA (m : Fp12) : Fp12 := (m ^ ((blsX + 1) / 3)) ^ (blsX + 1)
def stageB (a : Fp12) : Fp12 := a.frobenius * (a ^ blsX).conjugate
def stageC (b : Fp12) : Fp12 :=
  (b ^ blsX) ^ blsX * b.frobenius.frobenius * b.conjugate

theorem valid_easy (f : Fp12) : ValidBase (easy f) :=
  (valid_iff _).mpr (Fp12.easy_part_cyclotomic_relation f)

theorem valid_a {m : Fp12} (h : ValidBase m) : ValidBase (stageA m) :=
  subgroup_powers _ (subgroup_powers _ h _) _

theorem valid_b {a : Fp12} (h : ValidBase a) : ValidBase (stageB a) :=
  valid_mul (valid_frobenius h) (valid_conjugate (subgroup_powers _ h _))

theorem schedule_correct (f : Fp12) :
    stageC (stageB (stageA (easy f))) * easy f = finalExponentiation f := by
  have hm := valid_easy f
  have ha := valid_a hm
  have hb := valid_b ha
  unfold finalExponentiation
  change _ = (let m := easy f; let a := (m.cyclotomicPow ((blsX + 1) / 3)).cyclotomicPow (blsX + 1)
              let b := a.frobenius * (a.cyclotomicPow blsX).conjugate
              (b.cyclotomicPow blsX).cyclotomicPow blsX * b.frobenius.frobenius * b.conjugate * m)
  dsimp only
  rw [pow_eq hm, pow_eq (subgroup_powers _ hm _)]
  unfold stageA at ha
  rw [pow_eq ha]
  unfold stageB stageA at hb
  rw [pow_eq hb, pow_eq (subgroup_powers _ hb _)]
  rfl

theorem final_power (f : Fp12) : finalExponentiation f = f ^ finalExpExponent := by
  rw [← schedule_correct]
  simp only [stageC, stageB, stageA, easy, Fp12.inverse_eq_pow, Fp12.conjugate_eq_pow,
    Fp12.frobenius_eq_pow, ← pow_mul, ← pow_add]
  exact Fp12.pow_eq_pow_of_mod (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms schedule_correct
#print axioms final_power
end Crypto.BlsFinalExponentiation
