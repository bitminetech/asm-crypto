import Reference.BlsG1Uncompress

namespace Crypto.BlsKeyValidatePoint

open BlsFpNeg (FieldElement)
open BlsG1Neg (Point)
open BlsG1Uncompress (encodePoint)
open EthLib.Cryptography.Bls (G1)

/-- A successful key check returns the native Montgomery Jacobian point. -/
def reference (bytes : FieldElement) : Option Point :=
  (G1.keyValidatePoint bytes).toOption.map encodePoint

/-- The core ABI collapses all upstream error reasons to one public status. -/
def status (bytes : FieldElement) : BitVec 64 :=
  if (reference bytes).isSome then 0 else 5

end Crypto.BlsKeyValidatePoint
