import Reference.BlsFp2Inverse

namespace Crypto.BlsFp6Inverse

open Crypto.BlsFp6Neg (Element Value)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open EthLib.Cryptography.Bls (Fp6)

/-- Interpret the six canonical Montgomery coefficients using the pinned EthLib reference. -/
def reference (a : Element) : Value := fromFp6 (Fp6.inverse (toFp6 a))

end Crypto.BlsFp6Inverse
