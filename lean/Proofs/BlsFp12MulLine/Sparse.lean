import Reference.BlsFp12MulLine
import Proofs.BlsFp12Mul.Values

namespace Crypto.BlsFp12MulLine

open Crypto.BlsFp6Mul (Pair fromFp2 fromFp6 fp2_add fp2_mul fp2_sub fp2_nonresidue
  product reduced subtract nonresidue cross cross_reference add_reduced product_reduced)
open Crypto.BlsFp12Mul (fromFp6_injective)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue)
open EthLib.Cryptography.Bls (Fp Fp2 Fp6 Fp12)
open EthLib.Cryptography.Montgomery (Limbs)

set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

theorem fp2_injective : Function.Injective fromFp2 := by
  intro a b same
  have h := fromFp6_injective (a₁ := ⟨a, EthLib.Cryptography.Fp2.zero, EthLib.Cryptography.Fp2.zero⟩) (a₂ := ⟨b, EthLib.Cryptography.Fp2.zero, EthLib.Cryptography.Fp2.zero⟩)
    (congrArg (fun p : Pair => (p, fromFp2 EthLib.Cryptography.Fp2.zero, fromFp2 EthLib.Cryptography.Fp2.zero)) same)
  exact congrArg Fp6.c0 h

private theorem pair_canonical (a : Fp2) : reduced (fromFp2 a) := ⟨a.c0.lt, a.c1.lt⟩

private theorem fp2_zero : fromFp2 (EthLib.Cryptography.Fp2.zero : Fp2) = (0, 0) := by decide +kernel

private theorem product_zero (a : Pair) : product a (0, 0) = (0, 0) := by
  simp [product, referenceValue]

private theorem add_zero_pair (a : Pair) (valid : reduced a) :
    BlsFp6Mul.add a (0, 0) = a := by
  apply Prod.ext
  · simp [BlsFp6Mul.add, Nat.mod_eq_of_lt valid.1]
  · simp [BlsFp6Mul.add, Nat.mod_eq_of_lt valid.2]

private theorem zero_add_pair (a : Pair) (valid : reduced a) :
    BlsFp6Mul.add (0, 0) a = a := by
  rw [BlsFp6Mul.add_comm]
  exact add_zero_pair a valid

private theorem nonresidue_zero : nonresidue (0, 0) = (0, 0) := by decide +kernel

private theorem cross_shape (a b c d : Pair) :
    subtract (subtract (product (BlsFp6Mul.add a b) (BlsFp6Mul.add c d)) (product a c)) (product b d) =
      cross a b c d := rfl

private theorem product_add_zero (a b : Pair) : BlsFp6Mul.add (product a b) (0, 0) = product a b :=
  add_zero_pair _ (product_reduced _ _)

private theorem zero_add_product (a b : Pair) : BlsFp6Mul.add (0, 0) (product a b) = product a b :=
  zero_add_pair _ (product_reduced _ _)

private theorem nonresidue_add_zero (a b : Pair) :
    BlsFp6Mul.add (nonresidue (product a b)) (0, 0) = nonresidue (product a b) :=
  add_zero_pair _ ⟨Crypto.BlsFp2Mul.subtract_bound _ _, Crypto.BlsFp2Mul.add_bound _ _⟩

private theorem cross_add_zero (a b c d : Pair) :
    BlsFp6Mul.add (cross a b c d) (0, 0) = cross a b c d :=
  add_zero_pair _ (BlsFp6Mul.subtract_reduced _ _)

theorem fp2_add_zero (a : Fp2) : a + EthLib.Cryptography.Fp2.zero = a := by
  apply fp2_injective
  rw [fp2_add, fp2_zero, add_zero_pair _ (pair_canonical a)]

theorem fp2_zero_add (a : Fp2) : EthLib.Cryptography.Fp2.zero + a = a := by
  apply fp2_injective
  rw [fp2_add, fp2_zero, zero_add_pair _ (pair_canonical a)]

theorem fp2_add_comm (a b : Fp2) : a + b = b + a := by
  apply fp2_injective
  rw [fp2_add, fp2_add, BlsFp6Mul.add_comm]

theorem sparse01 (a : Fp6) (b0 b1 : Fp2) :
    Fp6.mul a ⟨b0, b1, EthLib.Cryptography.Fp2.zero⟩ = a.mulBy01 b0 b1 := by
  apply fromFp6_injective
  unfold fromFp6 Fp6.mul Fp6.mulBy01
  simp only [fp2_add, fp2_sub, fp2_mul, fp2_nonresidue, cross_shape]
  rw [cross_reference (fromFp2 a.c1) (fromFp2 a.c2), cross_reference (fromFp2 a.c0) (fromFp2 a.c2)]
  simp only [fp2_zero, product_zero, nonresidue_zero, zero_add_product, cross_add_zero]

theorem sparse1 (a : Fp6) (b1 : Fp2) :
    Fp6.mul a ⟨EthLib.Cryptography.Fp2.zero, b1, EthLib.Cryptography.Fp2.zero⟩ = a.mulBy1 b1 := by
  rw [sparse01]
  apply fromFp6_injective
  unfold fromFp6 Fp6.mulBy01 Fp6.mulBy1
  simp only [fp2_add, fp2_sub, fp2_mul, fp2_nonresidue, cross_shape, cross_reference]
  simp only [fp2_zero, product_zero, nonresidue_add_zero, product_add_zero, zero_add_product]

theorem sparse_product (a : Fp12) (c0 c2 c3 : Fp2) :
    Fp12.mul a ⟨⟨c0, c2, EthLib.Cryptography.Fp2.zero⟩, ⟨EthLib.Cryptography.Fp2.zero, c3, EthLib.Cryptography.Fp2.zero⟩⟩ =
      let t0 := a.c0.mulBy01 c0 c2
      let t1 := a.c1.mulBy1 c3
      ⟨t0 + t1.mulByV, (a.c0 + a.c1).mulBy01 c0 (c2 + c3) - t0 - t1⟩ := by
  unfold Fp12.mul
  change
    (⟨Fp6.mul a.c0 ⟨c0, c2, EthLib.Cryptography.Fp2.zero⟩ + (Fp6.mul a.c1 ⟨EthLib.Cryptography.Fp2.zero, c3, EthLib.Cryptography.Fp2.zero⟩).mulByV,
       Fp6.mul (a.c0 + a.c1) ⟨c0 + EthLib.Cryptography.Fp2.zero, c2 + c3, EthLib.Cryptography.Fp2.zero + EthLib.Cryptography.Fp2.zero⟩ -
         Fp6.mul a.c0 ⟨c0, c2, EthLib.Cryptography.Fp2.zero⟩ - Fp6.mul a.c1 ⟨EthLib.Cryptography.Fp2.zero, c3, EthLib.Cryptography.Fp2.zero⟩⟩ : Fp12) = _
  simp only [fp2_add_zero, sparse1]
  simp only [sparse01]

end Crypto.BlsFp12MulLine
