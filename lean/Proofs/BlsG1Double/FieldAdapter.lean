import Proofs.BlsG1Double.Plan
import Proofs.BlsFp6Mul.EthLibAdapter
import EthLib.Cryptography.Proofs.Bls.FpZMod

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 384

namespace Crypto.BlsG1Double

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFp6Mul (fromFp fromFp_toFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Montgomery (Limbs addLimbs_spec subLimbs_spec mulLimbs_spec)
open Crypto.BlsFpMul (radixInverse referenceValue)

private theorem zero_coordinates : fromFp (0 : Fp) = 0 := by decide +kernel

private theorem radix_inverse : ((2^384 : Nat) : ZMod modulus) * (radixInverse : ZMod modulus) = 1 := by
  rw [← Nat.cast_mul, ← ZMod.natCast_mod]
  decide +kernel

private theorem montgomery_product {n : Nat} [EthLib.Cryptography.Montgomery.Words n] [Limbs n]
    (M : EthLib.Cryptography.Montgomery.Modulus n) (a b : EthLib.Cryptography.Montgomery M) :
    (Limbs.val (a * b).limbs : ZMod M.p) * ((2^(32*n) : Nat) : ZMod M.p) =
      (Limbs.val a.limbs : ZMod M.p) * (Limbs.val b.limbs : ZMod M.p) := by
  have words := congrArg (Nat.cast : Nat → ZMod M.p) (mulLimbs_spec M a.limbs a.lt b.limbs).2
  simp only [ZMod.natCast_mod, Nat.cast_mul] at words
  rw [mul_comm]
  change ((2 ^ (32 * n) : Nat) : ZMod M.p) * (Limbs.val (M.mul a.limbs b.limbs) : ZMod M.p) = _
  rw [M.mul_spec a.limbs b.limbs a.lt]
  exact words

private theorem multiply_repr (a b : Fp) : fromFp (a * b) = referenceValue (fromFp a) (fromFp b) := by
  have h : ((fromFp (a * b) : Nat) : ZMod modulus) * ((2^384 : Nat) : ZMod modulus) =
      (fromFp a : ZMod modulus) * (fromFp b : ZMod modulus) :=
    montgomery_product Fp.params a b
  have eq : ((fromFp (a * b) : Nat) : ZMod modulus) =
      (referenceValue (fromFp a) (fromFp b) : ZMod modulus) := by
    rw [referenceValue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ← h, mul_assoc, radix_inverse, mul_one]
  have result := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt (show fromFp (a * b) < modulus from (a * b).lt),
    ZMod.val_natCast_of_lt (Crypto.BlsFp2Mul.multiply_bound _ _)] at result

private theorem add_repr (a b : Fp) : fromFp (a + b) = (fromFp a + fromFp b) % modulus := by
  change Limbs.val (EthLib.Cryptography.Montgomery.addCore a.limbs b.limbs Fp.params.pLimbs) = _
  rw [EthLib.Cryptography.Montgomery.addCore]
  exact addLimbs_spec Fp.params a.limbs b.limbs a.lt b.lt

private theorem sub_repr (a b : Fp) :
    fromFp (a - b) = (fromFp a + modulus - fromFp b) % modulus := by
  change Limbs.val (EthLib.Cryptography.Montgomery.subLimbs Fp.params a.limbs b.limbs) = _
  exact subLimbs_spec Fp.params a.lt b.lt

theorem Operation.field_residue (op : Operation) (a b : Fp) :
    fromFp (op.field a b) = op.residue (fromFp a) (fromFp b) := by
  cases op with
  | add => exact add_repr a b
  | sub => exact sub_repr a b
  | mul => exact multiply_repr a b

private theorem fromFp_injective : Function.Injective fromFp := by
  intro a b eq
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      have limbs : a = b := EthLib.Cryptography.Montgomery.Limbs.val_injective eq
      cases limbs
      rfl

theorem zero_predicate (a : Fp) : FieldOps.isZero a = (fromFp a == 0) := by
  change a.isZero = (fromFp a == 0)
  rw [Bool.eq_iff_iff, Fp.isZero_iff, beq_iff_eq]
  exact ⟨fun eq => (congrArg fromFp eq).trans zero_coordinates,
    fun eq => fromFp_injective (eq.trans zero_coordinates.symm)⟩

end Crypto.BlsG1Double
