import Reference.BlsMiller

set_option autoImplicit false

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

structure Pair where
  q : G2Xy
  p : G1Xy

def Pair.value (x : Pair) : Fp12 := millerLoop blsX x.q.decode x.p.decode

/-- Each pair contributes the pinned EthLib Miller loop before conjugation. -/
def reference : List Pair → Fp12
  | [] => Fp12.one
  | x :: xs => x.value * reference xs

end Crypto.BlsMillerLoop
