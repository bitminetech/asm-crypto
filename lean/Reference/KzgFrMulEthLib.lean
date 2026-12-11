import Reference.KzgFrInverse

namespace Crypto.Kzg.FrMul

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Montgomery (toZMod toZMod_injective toZMod_ofNat toZMod_mul)

private theorem toZMod_decodeValue (n : Nat) :
    toZMod (FrInverse.decodeValue n) = (n : ZMod Fr.params.p) * (radixInverse : ZMod Fr.params.p) := by
  change toZMod (EthLib.Cryptography.Montgomery.ofNat (n * radixInverse % modulus) : Fr) = _
  rw [toZMod_ofNat]
  change ((_ : Nat) : ZMod modulus) = (n : ZMod modulus) * (radixInverse : ZMod modulus)
  rw [ZMod.natCast_mod, Nat.cast_mul]

/-- Decoding the assembly's little-endian Montgomery residues preserves multiplication in EthLib.Fr. -/
theorem decode_reference (left right : ScalarBytes) :
    FrInverse.decode (referenceBytes left right) = FrInverse.decode left * FrInverse.decode right := by
  have small : referenceValue (ofLE left) (ofLE right) < 256 ^ 32 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have bytes : ofLE (referenceBytes left right) = referenceValue (ofLE left) (ofLE right) := by
    rw [referenceBytes, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt small]
  apply toZMod_injective
  rw [toZMod_mul]
  simp only [FrInverse.decode, toZMod_decodeValue, bytes, referenceValue]
  change ((_ : Nat) : ZMod modulus) * _ = _
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
  rw [mul_assoc]
  exact mul_mul_mul_comm _ _ _ _

end Crypto.Kzg.FrMul
