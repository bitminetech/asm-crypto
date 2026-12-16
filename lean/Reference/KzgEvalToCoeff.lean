import Reference.KzgFft
import Reference.KzgRootsOfUnity
import EthLib.Cryptography.Kzg.Polynomials

namespace Crypto.Kzg.EvalToCoeff
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open EthLib.Cryptography.Kzg (polynomialEvalToCoeff)

/-- Decode the evaluation-form polynomial and encode the coefficients in address order. -/
def reference (poly : List Nat) : List Nat :=
  (polynomialEvalToCoeff (poly.map decodeValue).toArray).toList.map encodeValue

end Crypto.Kzg.EvalToCoeff
