import Reference.BlsG1Uncompress
import EthLib.Cryptography.Exports.Bls

namespace Crypto.BlsG1Decode

open BlsFpNeg (FieldElement)
open BlsG1Neg (Point)
open BlsG1Uncompress (encodePoint)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (BlsError Fp G1)
open EthLib.Cryptography.Bls.Exports (decodeG1Export)

/-- The accepted point before either ABI serializes it. -/
def decoded (bytes : FieldElement) : Option (G1 Fp) :=
  (G1.uncompress bytes).toOption.filter G1.inSubgroup

/-- The native output contains the accepted point in Jacobian Montgomery form. -/
def reference (bytes : FieldElement) : Option Point :=
  (decoded bytes).map encodePoint

def status (bytes : FieldElement) : BitVec 64 :=
  if (reference bytes).isSome then 0 else 10

end Crypto.BlsG1Decode
