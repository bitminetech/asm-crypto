import Proofs.BlsSimpleSwu.Field
import Proofs.BlsG2Mul.Curve

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.BlsFp6Mul (fp2_add fp2_mul)

def shift : Fp2 := ⟨EthLib.Cryptography.Bls.Fp.ofNat 6,-EthLib.Cryptography.Bls.Fp.ofNat 6⟩

theorem injective : Function.Injective (fromFp2 : Fp2 → Nat × Nat) :=
  Function.LeftInverse.injective BlsSimpleSwu.decode_encode

theorem x_constant : (243 : Fp2) * k10 + 19 * shift ^ 3 = 0 := by
  apply injective
  simp only [pow_succ _ 2, pow_two, fp2_add, fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem x_linear : (27 : Fp2) * k11 = shift ^ 2 := by
  apply injective
  simp only [pow_two, fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem x_quadratic : (9 : Fp2) * k12 = 2 * shift := by
  apply injective
  simp only [fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem x_cubic : (9 : Fp2) * k13 = 1 := by
  apply injective
  simp only [fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem xd_constant : (k20 : Fp2) = shift ^ 2 := by
  apply injective
  simp only [pow_two, fp2_mul]
  decide +kernel

theorem xd_linear : (k21 : Fp2) = 2 * shift := by
  apply injective
  simp only [fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem y_constant : (729 : Fp2) * k30 + 47 * shift ^ 3 = 0 := by
  apply injective
  simp only [pow_succ _ 2, pow_two, fp2_add, fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem y_linear : (81 : Fp2) * k31 + 11 * shift ^ 2 = 0 := by
  apply injective
  simp only [pow_two, fp2_add, fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem y_quadratic : (27 : Fp2) * k32 + 3 * shift = 0 := by
  apply injective
  simp only [fp2_add, fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem y_cubic : (27 : Fp2) * k33 + 1 = 0 := by
  apply injective
  simp only [fp2_add, fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem yd_constant : (k40 : Fp2) = shift ^ 3 := by
  apply injective
  simp only [pow_succ _ 2, pow_two, fp2_mul]
  decide +kernel

theorem yd_linear : (k41 : Fp2) = 3 * shift ^ 2 := by
  apply injective
  simp only [pow_two, fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem yd_quadratic : (k42 : Fp2) = 3 * shift := by
  apply injective
  simp only [fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem a_scale : (3 : Fp2) * Aprime + 10 * shift ^ 2 = 0 := by
  apply injective
  simp only [pow_two, fp2_add, fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem b_scale : (108 : Fp2) * Bprime + 253 * shift ^ 3 = 0 := by
  apply injective
  simp only [pow_succ _ 2, pow_two, fp2_add, fp2_mul, Fp2.numeral_eq]
  decide +kernel

theorem twist_scale : (108 : Fp2) * G2.bTwist + shift ^ 3 = 0 := by
  apply injective
  simp only [pow_succ _ 2, pow_two, fp2_add, fp2_mul, Fp2.numeral_eq]
  decide +kernel

#print axioms injective
#print axioms x_constant
#print axioms x_linear
#print axioms x_quadratic
#print axioms x_cubic
#print axioms xd_constant
#print axioms xd_linear
#print axioms y_constant
#print axioms y_linear
#print axioms y_quadratic
#print axioms y_cubic
#print axioms yd_constant
#print axioms yd_linear
#print axioms yd_quadratic
#print axioms a_scale
#print axioms b_scale
#print axioms twist_scale

end Crypto.BlsHashToG2Point
