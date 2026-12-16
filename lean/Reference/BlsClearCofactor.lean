import Reference.BlsG2MulNegX

namespace Crypto.BlsClearCofactor
open EthLib.Cryptography.Bls (G1 G2)
open EthLib.Cryptography.Bls.HashToCurve (psi psi2 clearCofactor)
open Crypto.BlsG2MulNegX (positive negative)

/-- The native order retains the first positive multiple across the second call. -/
def reference (p : G2) : G2 :=
  let t1 := negative p
  let t2 := psi p
  let t5 := G1.add (psi2 (G1.double p)) (G1.neg t2)
  let t4 := negative (G1.add t1 t2)
  G1.add (G1.add (G1.add t5 t4) (positive p)) (G1.neg p)

def agrees (p q : G2) : Prop := G1.projectiveEq q (clearCofactor p) = true

end Crypto.BlsClearCofactor
