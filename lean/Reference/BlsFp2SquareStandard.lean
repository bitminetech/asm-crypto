import Reference.BlsFp2Square
import Reference.BlsFp6MulEthLib

namespace Crypto.BlsFp2SquareStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Mul (fromFp2 toFp2)
open EthLib.Base.ByteOrder (ofLE)

/-- Square using the pinned EthLib multiplication on Montgomery coefficients. -/
def ethlibReference (a : Element) : Nat × Nat :=
  let value := toFp2 (ofLE a.c0, ofLE a.c1)
  fromFp2 (value * value)

end Crypto.BlsFp2SquareStandard
