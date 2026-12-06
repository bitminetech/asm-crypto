import EthLib.Cryptography.Kzg.Fft
import Reference.KzgFrInverse

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals

open Crypto.Kzg.FrSub (ScalarBytes)
open EthLib.Cryptography.Kzg (shiftVals)

/-- Interpret each in-place scalar as an EthLib field element and preserve its Montgomery layout. -/
def reference (values : Array ScalarBytes) (factor : ScalarBytes) : Array ScalarBytes :=
  (shiftVals (values.map FrInverse.decode) (FrInverse.decode factor)).map FrInverse.encode

/-- The same independent field transform expressed in machine-word residues. -/
def referenceResidues (values : Array Nat) (factor : Nat) : Array Nat :=
  (shiftVals (values.map FrInverse.decodeValue) (FrInverse.decodeValue factor)).map FrInverse.encodeValue

end Crypto.Kzg.ShiftVals
