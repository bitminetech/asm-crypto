import Proofs.BlsPairingCheck.Product
import Proofs.BlsMillerLoop.Rows
import Proofs.BlsG2Affine.Arithmetic
import Proofs.BlsFp2Sqrt.Montgomery

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G1 G2 blsX millerLoop pairFactor pairingCheck finalExponentiation)

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 420000

open Crypto.BlsMillerLoop (readPair Pairs addr)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (toFp fromFp toFp2 reduced)
open Crypto.BlsG2Double (representative bytes_value)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp2Sqrt (roundtrip)

def G1Result (m : Arm64.Memory) (a : Word) (x : Pair) : Prop :=
  (readFp2 m (a+192#64)).values = BlsG1Affine.reference x.p

def G2Result (m : Arm64.Memory) (a : Word) (x : Pair) : Prop :=
  ((readFp2 m a).values,(readFp2 m (a+96#64)).values) = BlsG2Affine.reference x.q

variable {m : Arm64.Memory} {a : Word} {x : Pair}

theorem G1Result.canonical (h : G1Result m a x) :
    reduced (readFp2 m (a+192#64)).values := by
  unfold G1Result at h
  rw [h]
  exact ⟨(BlsG1Affine.decode x.p).toAffine.1.lt,(BlsG1Affine.decode x.p).toAffine.2.lt⟩

theorem G1Result.left (h : G1Result m a x) :
    (readPair m a).p.decode = x.decode.1.toAffine := by
  unfold G1Result at h
  simp only [readPair,BlsMiller.readP,BlsMiller.G1Xy.decode,Pair.decode,
    BlsFp2Add.Coefficients.bytes,BlsFpNeg.ofLE_words]
  simp only [BlsFp2Add.Coefficients.values] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only at hx hy
  rw [hx,hy]
  simp only [BlsG1Affine.reference,roundtrip]

theorem G2Result.right (h : G2Result m a x) :
    (readPair m a).q.decode = x.decode.2.toAffine := by
  have hx : (readFp2 m a).values = (BlsG2Affine.reference x.q).1 := congrArg Prod.fst h
  have hy : (readFp2 m (a+96#64)).values = (BlsG2Affine.reference x.q).2 := congrArg Prod.snd h
  simp only [readPair,BlsMiller.readQ,BlsMiller.G2Xy.decode,Pair.decode,bytes_value,hx,hy]
  exact BlsG2Affine.reference_decoded x.q

theorem prepared (finite : x.skip = false) (p : G1Result m a x) (q : G2Result m a x) :
    Prepared x (readPair m a) ∧ (readPair m a).Valid := by
  have first := p.canonical
  have second := BlsG2Affine.reference_canonical x.q
  have pair := q
  unfold G2Result at pair
  rw [← pair] at second
  refine ⟨⟨finite,p.left,q.right⟩,?_,?_,?_,?_⟩
  all_goals
    simp only [readPair,BlsMiller.readQ,BlsMiller.readP,BlsG2Neg.ValidCoordinate,BlsFpNeg.Valid,
      BlsFp2Add.Coefficients.bytes,BlsFpNeg.ofLE_words]
  · exact second.1
  · exact second.2
  · exact first.1
  · exact first.2

theorem append_entry {ys : List BlsMillerLoop.Pair} (present : Pairs m a ys) (finite : x.skip = false)
    (p : G1Result m (addr a ys.length) x) (q : G2Result m (addr a ys.length) x) :
    ∃ y, Prepared x y ∧ Pairs m a (ys ++ [y]) := by
  obtain ⟨prep,valid⟩ := prepared finite p q
  refine ⟨_,prep,?_⟩
  intro i hi
  by_cases h : i < ys.length
  · rw [List.getElem_append_left h]
    exact present i h
  · have eq : i = ys.length := by simp only [List.length_append,List.length_singleton] at hi;omega
    subst i
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self,List.getElem_cons_zero]
    exact ⟨trivial,valid⟩

#print axioms G1Result.canonical
#print axioms G1Result.left
#print axioms G2Result.right
#print axioms prepared
#print axioms append_entry

end Crypto.BlsPairingCheck
