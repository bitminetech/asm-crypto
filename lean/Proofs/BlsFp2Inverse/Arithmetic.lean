import Reference.BlsFp2Inverse
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp2Inverse

open Crypto.BlsFpNeg (FieldElement modulus modulus_positive)
open Crypto.BlsFpMul (referenceValue referenceBytes)
open Crypto.BlsFp6Mul (toFp fromFp toFp2 fromFp2 fromFp_toFp)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fp)

private theorem fromFp_injective : Function.Injective fromFp := by
  intro a b equal
  have limbs : a.limbs = b.limbs := EthLib.Cryptography.Montgomery.Limbs.val_injective equal
  cases a
  cases b
  cases limbs
  rfl

private theorem fromFp_zero : fromFp (0 : Fp) = 0 := by decide

private theorem fromFp_add (a b : Fp) :
    fromFp (a + b) = (fromFp a + fromFp b) % modulus := by
  have eq := congrArg Prod.fst (Crypto.BlsFp6Mul.fp2_add ⟨a, 0⟩ ⟨b, 0⟩)
  exact eq

private theorem fromFp_mul (a b : Fp) :
    fromFp (a * b) = referenceValue (fromFp a) (fromFp b) := by
  have eq := congrArg Prod.fst (Crypto.BlsFp6Mul.fp2_mul ⟨a, 0⟩ ⟨b, 0⟩)
  change fromFp (a * b - (0 : Fp) * 0) =
    Crypto.BlsFp2Mul.subtract (referenceValue (fromFp a) (fromFp b))
      (referenceValue (fromFp (0 : Fp)) (fromFp (0 : Fp))) at eq
  rw [mul_zero, sub_zero, fromFp_zero] at eq
  simpa [referenceValue, Crypto.BlsFp2Mul.subtract, Nat.mod_eq_of_lt
    (Crypto.BlsFp2Mul.multiply_bound (fromFp a) (fromFp b))] using eq

private theorem fromFp_neg (a : Fp) :
    fromFp (-a) = (modulus - fromFp a) % modulus := by
  have eq := congrArg Prod.fst (Crypto.BlsFp6Mul.fp2_sub ⟨0, 0⟩ ⟨a, 0⟩)
  change fromFp ((0 : Fp) - a) = Crypto.BlsFp2Mul.subtract (fromFp (0 : Fp)) (fromFp a) at eq
  simpa [fromFp_zero, Crypto.BlsFp2Mul.subtract] using eq

set_option exponentiation.threshold 384 in
private theorem word (n : Nat) (canonical : n < modulus) : ofLE (toLE 48 n) = n := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (Nat.lt_trans canonical (by decide))

def kernelNorm (a : Crypto.BlsFp2Add.Element) : Nat :=
  Crypto.BlsFpAdd.reference (referenceBytes a.c0 a.c0) (referenceBytes a.c1 a.c1)

def kernel (a : Crypto.BlsFp2Add.Element) : Nat × Nat :=
  let inverse := Crypto.BlsFpInverse.reference (toLE 48 (kernelNorm a))
  (ofLE (referenceBytes a.c0 inverse), Crypto.BlsFpNeg.reference (referenceBytes a.c1 inverse))

theorem kernel_eq_reference (a : Crypto.BlsFp2Add.Element)
    (lo : ofLE a.c0 < modulus) (hi : ofLE a.c1 < modulus) : kernel a = reference a := by
  let x := toFp (ofLE a.c0)
  let y := toFp (ofLE a.c1)
  have xval : fromFp x = ofLE a.c0 := (fromFp_toFp _).trans (Nat.mod_eq_of_lt lo)
  have yval : fromFp y = ofLE a.c1 := (fromFp_toFp _).trans (Nat.mod_eq_of_lt hi)
  let n := x * x + y * y
  have norm : kernelNorm a = fromFp n := by
    unfold kernelNorm Crypto.BlsFpAdd.reference referenceBytes
    rw [word _ (Crypto.BlsFp2Mul.multiply_bound _ _), word _ (Crypto.BlsFp2Mul.multiply_bound _ _)]
    change _ = fromFp (x * x + y * y)
    simp only [fromFp_add, fromFp_mul, xval, yval]
  have nReduced : fromFp n < modulus := n.lt
  have invertedReduced : fromFp n.inverse < modulus := n.inverse.lt
  have recover : toFp (fromFp n) = n := by
    have h := fromFp_toFp (fromFp n)
    rw [Nat.mod_eq_of_lt nReduced] at h
    exact fromFp_injective h
  have inv : ofLE (Crypto.BlsFpInverse.reference (toLE 48 (kernelNorm a))) = fromFp n.inverse := by
    unfold Crypto.BlsFpInverse.reference
    rw [norm, word _ nReduced, recover, word _ invertedReduced]
  unfold kernel reference
  change (_, _) = (fromFp (x * n.inverse), fromFp (-(y * n.inverse)))
  simp only [referenceBytes, word _ (Crypto.BlsFp2Mul.multiply_bound _ _), Crypto.BlsFpNeg.reference,
    inv, fromFp_mul, fromFp_neg, xval, yval]

end Crypto.BlsFp2Inverse
