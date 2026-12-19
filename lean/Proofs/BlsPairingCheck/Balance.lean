import Proofs.BlsPairingCheck.Product

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G1 G2 blsX millerLoop pairFactor pairingCheck finalExponentiation)

/-- The answer after the pending group and unread suffix are consumed.
The next point may be examined only while the pending group has room. -/
structure Balance (answer : Bool) (a : Fp12) (ys : List BlsMillerLoop.Pair)
    (xs : List Pair) : Prop where
  size : ys.length ≤ 4
  result : answer = (finalExponentiation (accumulate (flush a ys) xs)).isOne

variable {answer : Bool} {a : Fp12} {ys : List BlsMillerLoop.Pair}
  {xs : List Pair} {x : Pair} {y : BlsMillerLoop.Pair}

theorem initial (xs : List Pair) : Balance (reference xs) Fp12.one [] xs :=
  ⟨by decide,by rw [empty,final]⟩

theorem Balance.omit_pair (h : Balance answer a ys (x :: xs)) (ignored : x.skip = true) :
    Balance answer a ys xs :=
  ⟨h.size,h.result.trans (by rw [skip _ _ ignored])⟩

theorem Balance.enqueue (h : Balance answer a ys (x :: xs)) (room : ys.length < 4)
    (ready : Prepared x y) : Balance answer a (ys ++ [y]) xs := by
  refine ⟨?_,h.result.trans (by rw [ready.include_pair])⟩
  rw [List.length_append,List.length_singleton]
  exact room

theorem Balance.commit (h : Balance answer a ys xs) : Balance answer (flush a ys) [] xs :=
  ⟨by decide,by rw [empty];exact h.result⟩

theorem Balance.done (h : Balance answer a [] []) :
    answer = (finalExponentiation a).isOne := by
  have v := h.result
  rw [empty] at v
  exact v

theorem Balance.test_one (h : Balance answer a [] []) :
    answer = true ↔ finalExponentiation a = 1 := by rw [h.done,Fp12.isOne_iff]

#print axioms initial
#print axioms Balance.omit_pair
#print axioms Balance.enqueue
#print axioms Balance.commit
#print axioms Balance.done
#print axioms Balance.test_one

end Crypto.BlsPairingCheck
