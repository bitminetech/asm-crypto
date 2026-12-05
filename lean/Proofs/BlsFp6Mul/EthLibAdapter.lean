import Reference.BlsFp6MulEthLib
import Proofs.BlsFp6Mul.Plan

namespace Crypto.BlsFp6Mul

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (radixInverse referenceValue)
open EthLib.Cryptography.Bls (Fp Fp2 Fp6)
open EthLib.Cryptography.Montgomery (Limbs)
open EthLib.Cryptography.Montgomery (addLimbs_spec subLimbs_spec mulLimbs_spec)

private theorem fromFp_canonical (a : Fp) : fromFp a < modulus := a.lt

set_option exponentiation.threshold 384 in
theorem fromFp_toFp (n : Nat) : fromFp (toFp n) = n % modulus := by
  have lt : n % modulus < 2 ^ (32 * 12) := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [fromFp, toFp, Limbs.val_ofNat, Nat.mod_eq_of_lt lt]

private theorem fp_add (a b : Fp) : fromFp (a + b) = (fromFp a + fromFp b) % modulus := by
  change Limbs.val (EthLib.Cryptography.Montgomery.addCore a.limbs b.limbs Fp.params.pLimbs) = _
  rw [EthLib.Cryptography.Montgomery.addCore]
  exact addLimbs_spec Fp.params a.limbs b.limbs a.lt b.lt

private theorem fp_sub (a b : Fp) : fromFp (a - b) = Crypto.BlsFp2Mul.subtract (fromFp a) (fromFp b) := by
  change Limbs.val (EthLib.Cryptography.Montgomery.subLimbs Fp.params a.limbs b.limbs) = _
  exact subLimbs_spec Fp.params a.lt b.lt

private theorem radix_inverse : ((2^384 : Nat) : ZMod modulus) * (radixInverse : ZMod modulus) = 1 := by
  rw [← Nat.cast_mul]
  rw [← ZMod.natCast_mod]
  decide +kernel

private theorem raw_mul {n : Nat} [EthLib.Cryptography.Montgomery.Words n] [Limbs n]
    (M : EthLib.Cryptography.Montgomery.Modulus n) (a b : EthLib.Cryptography.Montgomery M) :
    (Limbs.val (a * b).limbs : ZMod M.p) * ((2^(32*n) : Nat) : ZMod M.p) =
      (Limbs.val a.limbs : ZMod M.p) * (Limbs.val b.limbs : ZMod M.p) := by
  have words := congrArg (Nat.cast : Nat → ZMod M.p) (mulLimbs_spec M a.limbs a.lt b.limbs).2
  simp only [ZMod.natCast_mod, Nat.cast_mul] at words
  rw [mul_comm]
  change ((2 ^ (32 * n) : Nat) : ZMod M.p) * (Limbs.val (M.mul a.limbs b.limbs) : ZMod M.p) = _
  rw [M.mul_spec a.limbs b.limbs a.lt]
  exact words

private theorem fp_mul (a b : Fp) : fromFp (a * b) = referenceValue (fromFp a) (fromFp b) := by
  have h : ((fromFp (a * b) : Nat) : ZMod modulus) * ((2^384 : Nat) : ZMod modulus) =
      (fromFp a : ZMod modulus) * (fromFp b : ZMod modulus) :=
    raw_mul Fp.params a b
  have eq : ((fromFp (a * b) : Nat) : ZMod modulus) =
      (referenceValue (fromFp a) (fromFp b) : ZMod modulus) := by
    rw [referenceValue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ← h, mul_assoc, radix_inverse, mul_one]
  have vals := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt (fromFp_canonical _), ZMod.val_natCast_of_lt (Crypto.BlsFp2Mul.multiply_bound _ _)] at vals

theorem fp2_add (a b : Fp2) : fromFp2 (a + b) = add (fromFp2 a) (fromFp2 b) :=
  Prod.ext (fp_add a.c0 b.c0) (fp_add a.c1 b.c1)

theorem fp2_sub (a b : Fp2) : fromFp2 (a - b) = subtract (fromFp2 a) (fromFp2 b) :=
  Prod.ext (fp_sub a.c0 b.c0) (fp_sub a.c1 b.c1)

theorem fp2_mul (a b : Fp2) : fromFp2 (a * b) = product (fromFp2 a) (fromFp2 b) := by
  unfold fromFp2 product
  change (fromFp (a.c0 * b.c0 - a.c1 * b.c1), fromFp (a.c0 * b.c1 + a.c1 * b.c0)) = _
  rw [fp_sub, fp_add, fp_mul, fp_mul, fp_mul, fp_mul]
  rfl

theorem fp2_nonresidue (a : Fp2) : fromFp2 a.mulByOnePlusI = nonresidue (fromFp2 a) :=
  Prod.ext (fp_sub a.c0 a.c1) (fp_add a.c0 a.c1)

def canonical (a : Crypto.BlsFp6Neg.Element) : Prop := ∀ i : Fin 3, reduced (coefficients a i)

private theorem decoded_pair (a : Pair) (valid : reduced a) : fromFp2 (toFp2 a) = a := by
  exact Prod.ext ((fromFp_toFp a.1).trans (Nat.mod_eq_of_lt valid.1))
    ((fromFp_toFp a.2).trans (Nat.mod_eq_of_lt valid.2))

private theorem fp6_unfold (a b : Fp6) :
    fromFp6 (Fp6.mul a b) =
    (add (nonresidue (cross (fromFp2 a.c1) (fromFp2 a.c2) (fromFp2 b.c1) (fromFp2 b.c2)))
      (product (fromFp2 a.c0) (fromFp2 b.c0)),
    add (cross (fromFp2 a.c0) (fromFp2 a.c1) (fromFp2 b.c0) (fromFp2 b.c1))
      (nonresidue (product (fromFp2 a.c2) (fromFp2 b.c2))),
    add (cross (fromFp2 a.c0) (fromFp2 a.c2) (fromFp2 b.c0) (fromFp2 b.c2))
      (product (fromFp2 a.c1) (fromFp2 b.c1))) := by
  unfold fromFp6 Fp6.mul cross
  simp only [fp2_add, fp2_sub, fp2_mul, fp2_nonresidue]

set_option maxHeartbeats 6000000 in
theorem ethlib_agreement (a b : Crypto.BlsFp6Neg.Element) (validA : canonical a) (validB : canonical b) :
    ethlibReference a b = reference a b := by
  have first (x : Crypto.BlsFp6Neg.Element) (h : canonical x) :
      fromFp2 (toFp6 x).c0 = coefficients x 0 :=
    decoded_pair _ (h 0)
  have middle (x : Crypto.BlsFp6Neg.Element) (h : canonical x) :
      fromFp2 (toFp6 x).c1 = coefficients x 1 :=
    decoded_pair _ (h 1)
  have last (x : Crypto.BlsFp6Neg.Element) (h : canonical x) :
      fromFp2 (toFp6 x).c2 = coefficients x 2 :=
    decoded_pair _ (h 2)
  unfold ethlibReference
  rw [fp6_unfold, first a validA, middle a validA, last a validA, first b validB, middle b validB, last b validB]
  simp only [cross_reference, coefficients, product_reference, reference]
  rw [add_comm (nonresidue _) (Crypto.BlsFp2Mul.reference a.c0 b.c0)]
  have reorder (x y z : Pair) : add (add x y) z = add (add x z) y := by
    rw [add_assoc x y z, add_comm y z, ← add_assoc x z y]
  rw [reorder (Crypto.BlsFp2Mul.reference a.c0 b.c2)]

end Crypto.BlsFp6Mul
