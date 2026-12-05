import Reference.BlsFp6MulEthLib

namespace Crypto.BlsFpPow

open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fp)

/-- The six input exponent limbs encode one unsigned little-endian integer. -/
def exponentValue (exponent : FieldElement) : Nat := ofLE exponent

/-- The base and result use the assembly ABI's Montgomery representation. -/
def reference (base exponent : FieldElement) : FieldElement :=
  toLE 48 (fromFp (Fp.powNat (toFp (ofLE base)) (exponentValue exponent)))

end Crypto.BlsFpPow
