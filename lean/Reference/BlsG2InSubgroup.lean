import Reference.BlsG2MulNegX
import EthLib.Cryptography.Bls.Compress

namespace Crypto.BlsG2InSubgroup
open EthLib.Cryptography.Bls (G1 G2)
open EthLib.Cryptography.Bls.HashToCurve (psi)
open Crypto.BlsG2MulNegX (positive)

/-- The signed BLS parameter is negative, so the test computes ψ(P) + [|x|]P. -/
def test (p : G2) : Bool := (G1.add (psi p) (positive p)).isInfinity

end Crypto.BlsG2InSubgroup
