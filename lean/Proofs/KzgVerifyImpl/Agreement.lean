import Proofs.KzgVerifyImpl.Projective
import Proofs.KzgVerifyImpl.Scalar

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open EthLib.Cryptography.Bls (Fp G1 G2 pairFactor pairingCheck)
open Crypto.BlsPairingCheck (Pair)

def first (a : Input) : G1 Fp :=
  G1.add a.commitment (BlsG1Mul.reference (-a.y).val G1.generator)

def second (a : Input) : G2 :=
  G1.add a.setup (BlsG2Mul.reference (-a.z).val G2.generator)

theorem first_factor (a : Input) (h : BlsG1Double.onCurve a.commitment) (q : G2) :
    pairFactor (first a,q) =
      pairFactor (G1.add a.commitment (G1.mul G1.generator (-a.y)),q) := by
  obtain ⟨inf,aff⟩ := projected (g1_delta _ h (-a.y))
  simp only [first,pairFactor,inf,aff]

theorem second_factor (a : Input) (h : BlsG2Double.onCurve a.setup) (p : G1 Fp) :
    pairFactor (p,second a) =
      pairFactor (p,G1.add a.setup (G1.mul G2.generator (-a.z))) := by
  obtain ⟨inf,aff⟩ := BlsHashToG2.projected _ _ (g2_delta _ h (-a.z))
  simp only [second,pairFactor,inf,aff]

theorem agree (a : Input) (c : BlsG1Double.onCurve a.commitment)
    (s : BlsG2Double.onCurve a.setup) (x y : Pair)
    (hx : x.decode = (first a,G1.neg G2.generator))
    (hy : y.decode = (a.proof,second a)) :
    BlsPairingCheck.reference [x,y] = reference a := by
  have eq : ([x,y].map Pair.decode).toArray =
      #[(first a,G1.neg G2.generator),(a.proof,second a)] := by
    simp only [List.map_cons,List.map_nil,hx,hy]
  rw [BlsPairingCheck.reference,eq]
  unfold reference EthLib.Cryptography.Kzg.verifyKzgProofWith
  simp only [pairingCheck,List.filterMap_toArray,List.filterMap_cons,
    first_factor a c,second_factor a s]

#print axioms first_factor
#print axioms second_factor
#print axioms agree

end Crypto.Kzg.VerifyImpl
