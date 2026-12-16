import Reference.BlsG2Mul
import EthLib.Cryptography.Bls.HashToCurve

namespace Crypto.BlsG2MulNegX
open EthLib.Cryptography.Bls (G1 G2 blsX)

/-- Both signs are needed by the cofactor formula. The first result is retained
    so that the caller never has to negate a borrowed coordinate in place. -/
def positive (p : G2) : G2 := BlsG2Mul.reference blsX p
def negative (p : G2) : G2 := G1.neg (positive p)

def agrees (p u v : G2) : Prop :=
  G1.projectiveEq u (G1.mulNat p blsX) = true ∧
  G1.projectiveEq v (EthLib.Cryptography.Bls.HashToCurve.mulNegX p) = true

end Crypto.BlsG2MulNegX
