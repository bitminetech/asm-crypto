import Reference.BlsG1Affine
import Reference.BlsG2Affine
import Reference.BlsMillerLoop

set_option autoImplicit false

namespace Crypto.BlsPairingCheck

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G1 G2 blsX millerLoop pairFactor pairingCheck finalExponentiation)

structure Pair where
  p : BlsG1Neg.Point
  q : BlsG2Neg.Point

def Pair.decode (x : Pair) : G1 Fp × G2 := (BlsG1Affine.decode x.p, BlsG2Affine.decode x.q)

def Pair.skip (x : Pair) : Bool := x.decode.1.isInfinity || x.decode.2.isInfinity

/-- Public Jacobian inputs in PairList order, including any pairs at infinity. -/
def reference (xs : List Pair) : Bool := pairingCheck (xs.map Pair.decode).toArray

end Crypto.BlsPairingCheck
