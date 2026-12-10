import Reference.BlsFp6MulEthLib
import Reference.BlsG1Neg
import EthLib.Cryptography.Bls.Compress

namespace Crypto.BlsG1Uncompress

open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsG1Neg (Point)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fp G1)

/-- Serialize the exact Jacobian coordinates in the core ABI's Montgomery layout. -/
def encodePoint (p : G1 Fp) : Point :=
  ⟨toLE 48 (fromFp p.x), toLE 48 (fromFp p.y), toLE 48 (fromFp p.z)⟩

/-- Decode the public compressed input with the pinned EthLib function. -/
def reference (bytes : FieldElement) : Option Point :=
  (G1.uncompress bytes).toOption.map encodePoint

def status (bytes : FieldElement) : BitVec 64 :=
  if (reference bytes).isSome then 0 else 10

end Crypto.BlsG1Uncompress
