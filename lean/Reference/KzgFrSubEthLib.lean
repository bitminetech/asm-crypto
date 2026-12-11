import Reference.KzgFrInverse

namespace Crypto.Kzg.FrSub

open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Montgomery (toZMod toZMod_injective toZMod_ofNat toZMod_sub)
open Crypto.Kzg.FrMul (radixInverse)

/-- The pinned EthLib operation on raw canonical representatives. -/
def reference (left right : ScalarBytes) : Nat :=
  (Fr.ofNat (ofLE left) - Fr.ofNat (ofLE right)).val

private theorem cast_difference (x y : Nat) (bound : y < modulus) :
    (((x + modulus - y) % modulus : Nat) : ZMod Fr.params.p) =
      (x : ZMod Fr.params.p) - (y : ZMod Fr.params.p) := by
  change ((_ : Nat) : ZMod modulus) = (x : ZMod modulus) - (y : ZMod modulus)
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

theorem reference_modular (left right : ScalarBytes) (validRight : ofLE right < modulus) :
    reference left right = (ofLE left + modulus - ofLE right) % modulus := by
  unfold reference
  rw [Fr.val_eq, toZMod_sub]
  change (toZMod (EthLib.Cryptography.Montgomery.ofNat (ofLE left) : Fr) -
    toZMod (EthLib.Cryptography.Montgomery.ofNat (ofLE right) : Fr)).val = _
  rw [toZMod_ofNat, toZMod_ofNat, ← cast_difference _ _ validRight, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

theorem reference_bytes (left right : ScalarBytes) (validRight : ofLE right < modulus) :
    referenceBytes left right = toLE 32 (reference left right) := by
  rw [referenceBytes, reference_modular left right validRight]

private theorem toZMod_decodeValue (n : Nat) :
    toZMod (FrInverse.decodeValue n) = (n : ZMod Fr.params.p) * (radixInverse : ZMod Fr.params.p) := by
  change toZMod (EthLib.Cryptography.Montgomery.ofNat (n * radixInverse % modulus) : Fr) = _
  rw [toZMod_ofNat]
  change ((_ : Nat) : ZMod modulus) = (n : ZMod modulus) * (radixInverse : ZMod modulus)
  rw [ZMod.natCast_mod, Nat.cast_mul]

/-- The original byte convention uses the inverse of the assembly Montgomery radix. -/
theorem decode_reference (left right : ScalarBytes) (validRight : ofLE right < modulus) :
    FrInverse.decode (referenceBytes left right) = FrInverse.decode left - FrInverse.decode right := by
  have fits : (ofLE left + modulus - ofLE right) % modulus < 256 ^ 32 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have bytes : ofLE (referenceBytes left right) = (ofLE left + modulus - ofLE right) % modulus := by
    rw [referenceBytes, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt fits]
  apply toZMod_injective
  rw [toZMod_sub]
  simp only [FrInverse.decode, toZMod_decodeValue, bytes, cast_difference _ _ validRight, sub_mul]

theorem reference_canonical (left right : ScalarBytes) : reference left right < modulus :=
  Fr.val_lt _

theorem decode_of_raw_result {out left right : ScalarBytes}
    (validRight : ofLE right < modulus) (bytes : out = toLE 32 (reference left right)) :
    FrInverse.decode out = FrInverse.decode left - FrInverse.decode right := by
  rw [bytes, ← reference_bytes left right validRight]
  exact decode_reference left right validRight

end Crypto.Kzg.FrSub
