import Reference.BlsFpCanonical

namespace Crypto.BlsFpToBytes

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFpCanonical (decode)
open EthLib.Base.ByteOrder (ofLE toBE_eq_reverse_toLE)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fp)

/-- The pinned EthLib big-endian field encoding under the native input layout. -/
def reference (input : FieldElement) : List UInt8 :=
  if valid : ofLE input < modulus then (Fp.toBytesBE (decode input valid)).data.toList else []

theorem reverse_normalized (input : FieldElement) (valid : ofLE input < modulus) :
    reference input = (Crypto.BlsFpCanonical.referenceBytes input).reverse.toList := by
  unfold reference Crypto.BlsFpCanonical.referenceBytes
  rw [dif_pos valid, dif_pos valid]
  change (Montgomery.toBytesBE (decode input valid)).data.toList = _
  rw [Montgomery.toBytesBE_eq, toBE_eq_reverse_toLE, Fp.val]

end Crypto.BlsFpToBytes
