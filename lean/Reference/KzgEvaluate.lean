import Reference.KzgBatchInverse
import Reference.KzgDomain
import EthLib.Cryptography.Kzg.Polynomials

namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open EthLib.Cryptography.Kzg (evaluatePolynomialInEvaluationForm)

/-- Decode the public point and the 4096 Montgomery values in domain order.
    Retain EthLib's width check and encode the successful field result. -/
def reference (z : Nat) (poly : List Nat) :=
  (evaluatePolynomialInEvaluationForm (poly.map decodeValue).toArray (decodeValue z)).map encodeValue

end Crypto.Kzg.Evaluate
