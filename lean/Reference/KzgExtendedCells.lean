import Reference.KzgFrInverse
import EthLib.Cryptography.Kzg.Cells

namespace Crypto.Kzg.ExtendedCells
open Crypto.Kzg.FrInverse (decodeValue)
open EthLib.Cryptography.Kzg (Cell extendedEvaluations cellsOfExtendedEvaluations)

/-- The input consists of Montgomery coefficients in increasing degree order. -/
def evaluations (input : List Nat) :=
  extendedEvaluations (input.map decodeValue).toArray

def reference (input : List Nat) : Array Cell :=
  cellsOfExtendedEvaluations (evaluations input)

end Crypto.Kzg.ExtendedCells
