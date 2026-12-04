import Reference.KzgFrCanonical
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Kzg.FrToBytes

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrMul (radixInverse)
open EthLib.Base.ByteOrder (ofLE toBE toBE_eq_reverse_toLE)

/-- Serializes the scalar recovered from a little-endian Montgomery representative. -/
def referenceBytes (a : ScalarBytes) : ScalarBytes :=
  toBE 32 (ofLE a * radixInverse % modulus)

theorem canonical_bytes (a : ScalarBytes) :
    (Crypto.Kzg.FrCanonical.referenceBytes a).reverse = referenceBytes a := by
  exact (toBE_eq_reverse_toLE 32 _).symm

end Crypto.Kzg.FrToBytes
