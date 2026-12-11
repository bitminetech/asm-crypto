import Reference.KzgFrCanonical
import EthLib.Cryptography.Proofs.Montgomery

namespace Crypto.Kzg.FrToBytes

open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.Kzg.FrInverse (decode)
open EthLib.Base.ByteOrder (toBE toBE_eq_reverse_toLE)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fr)

/-- Serialize the inverse-radix decoded scalar in the native 32-byte output layout. -/
def referenceBytes (a : ScalarBytes) : ScalarBytes := toBE 32 (Fr.val (decode a))

theorem reference_layout (a : ScalarBytes) :
    (referenceBytes a).toList = (Fr.toBytesBE (decode a)).data.toList := by
  change _ = (Montgomery.toBytesBE (decode a)).data.toList
  rw [Montgomery.toBytesBE_eq]
  rw [referenceBytes, Fr.val]

theorem canonical_bytes (a : ScalarBytes) :
    (Crypto.Kzg.FrCanonical.referenceBytes a).reverse = referenceBytes a := by
  exact (toBE_eq_reverse_toLE 32 _).symm

end Crypto.Kzg.FrToBytes
