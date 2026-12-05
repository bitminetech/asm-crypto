import EthLib.Cryptography.Bls.Compress
import Reference.BlsFpCanonical

namespace Crypto.BlsFpSignBit

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFpCanonical (decode referenceBytes)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp)

def reference (input : FieldElement) : BitVec 64 :=
  if valid : ofLE input < modulus then BitVec.ofNat 64 (Fp.signBit (decode input valid)).toNat else 0

theorem reference_normalized (input : FieldElement) (valid : ofLE input < modulus) :
    reference input =
      BitVec.ofNat 64 (decide (modulus - ofLE (referenceBytes input) < ofLE (referenceBytes input))).toNat := by
  have fit : (decode input valid).val < modulus := by
    unfold Fp.val
    rw [EthLib.Cryptography.Montgomery.toNat_eq]
    haveI : NeZero Fp.params.p := ⟨by decide +kernel⟩
    exact ZMod.val_lt _
  have width : (decode input valid).val < 256 ^ 48 := fit.trans (by decide +kernel)
  unfold reference referenceBytes
  rw [dif_pos valid, dif_pos valid, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt width,
    Fp.signBit, Crypto.BlsFpCanonical.modulus_agrees]

end Crypto.BlsFpSignBit
