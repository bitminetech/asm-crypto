import Reference.KzgFft
import Reference.KzgRootsOfUnity
import Reference.KzgShiftVals
import EthLib.Cryptography.Kzg.Cells

set_option autoImplicit false
namespace Crypto.Kzg.Interpolate
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open EthLib.Cryptography.Kzg (interpolateCosetEvals KzgError)

/-- The 64 evaluation residues are in the bit-reversed cell order. -/
def reference (v : List Nat) (h : Nat) : Except KzgError (List Nat) :=
  (interpolateCosetEvals (decodeValue h) (v.map decodeValue).toArray).map
    fun p => p.toList.map encodeValue

end Crypto.Kzg.Interpolate
