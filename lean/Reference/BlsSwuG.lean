import Reference.BlsFp6MulEthLib
import EthLib.Cryptography.Bls.HashToCurve

namespace Crypto.BlsSwuG

open Crypto.BlsFp6Mul (toFp2 fromFp2)
open EthLib.Cryptography.Bls (Fp2)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime)

/-- The polynomial evaluated at both candidates in EthLib's simplified SWU map. -/
def curveValue (x : Fp2) : Fp2 := x * x * x + Aprime * x + Bprime

def referenceValue (x : Nat × Nat) : Nat × Nat := fromFp2 (curveValue (toFp2 x))

end Crypto.BlsSwuG
