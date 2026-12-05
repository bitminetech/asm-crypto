import Proofs.BlsFpPow.Window
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFpPow

set_option exponentiation.threshold 512

open Crypto.BlsFp6Mul (fromFp toFp fromFp_toFp)
open Crypto.BlsFpMul (referenceValue radixInverse)
open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fp)
open EthLib.Cryptography.Montgomery (Limbs)

def montgomeryOne : Nat := 2 ^ 384 % modulus

theorem encoded_one : fromFp (1 : Fp) = montgomeryOne := by
  change Limbs.val Fp.params.r1 = _
  rw [Fp.params.r1_spec]
  rfl

theorem encoded_input (x : FieldElement) (canonical : ofLE x < modulus) :
    fromFp (toFp (ofLE x)) = ofLE x :=
  (fromFp_toFp _).trans (Nat.mod_eq_of_lt canonical)

private theorem inverse_radix : (Montgomery.radix Fp.params) * (radixInverse : ZMod Fp.params.p) = 1 := by
  change ((2^384 : Nat) : ZMod Fp.params.p) * (radixInverse : ZMod Fp.params.p) = 1
  rw [← Nat.cast_mul, ← ZMod.natCast_mod]
  decide +kernel

theorem encoded_product (a b : Fp) :
    fromFp (a * b) = referenceValue (fromFp a) (fromFp b) := by
  have raw : (fromFp (a * b) : ZMod Fp.params.p) * Montgomery.radix Fp.params =
      (fromFp a : ZMod Fp.params.p) * (fromFp b : ZMod Fp.params.p) :=
    Montgomery.Internal.mulLimbs_cast a.limbs a.lt b.limbs
  have cast : (fromFp (a * b) : ZMod Fp.params.p) =
      (referenceValue (fromFp a) (fromFp b) : ZMod Fp.params.p) := by
    unfold referenceValue
    change (_ : ZMod Fp.params.p) = ((fromFp a * fromFp b * radixInverse % Fp.params.p : Nat) : ZMod Fp.params.p)
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ← raw, mul_assoc, inverse_radix, mul_one]
  have value := congrArg ZMod.val cast
  rwa [ZMod.val_natCast_of_lt (show fromFp (a * b) < Fp.params.p from (a * b).lt),
    ZMod.val_natCast_of_lt (show referenceValue (fromFp a) (fromFp b) < Fp.params.p from Nat.mod_lt _ Fp.params.pos)]
    at value

theorem table_next (a : Fp) (i : Nat) :
    referenceValue (fromFp (Fp.powNat a i)) (fromFp a) = fromFp (Fp.powNat a (i + 1)) := by
  rw [← encoded_product, power_successor]

end Crypto.BlsFpPow
