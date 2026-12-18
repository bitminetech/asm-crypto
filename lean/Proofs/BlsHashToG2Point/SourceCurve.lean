import Proofs.BlsG2Uncompress.SquareRoot
import Proofs.BlsG2Mul.Curve
import Proofs.BlsSimpleSwu.Plan

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

def sourceCurve (x y : Fp2) : Prop := y ^ 2 = x ^ 3 + Aprime * x + Bprime

theorem chosen_square (u x y : Fp2)
    (eq : EthLib.Cryptography.Fp2.sqrt (x*x*x + Aprime*x + Bprime) = some y) :
    sourceCurve x (if u.sgn0 = y.sgn0 then y else -y) := by
  have h := Crypto.BlsG2Uncompress.sqrt_square eq
  unfold sourceCurve
  split <;> simp only [even_two.neg_pow, pow_two, pow_succ _ 2, h]

theorem candidates_curve (u z a x y : Fp2)
    (result : BlsSimpleSwu.candidates u z a = .ok (x,y)) : sourceCurve x y := by
  unfold BlsSimpleSwu.candidates at result
  cases h : (BlsSimpleSwu.polynomial a).sqrt with
  | some y' =>
    rw [h] at result
    have eq : (a,BlsSimpleSwu.oriented u y') = (x,y) := Except.ok.inj result
    rw [← (Prod.mk.inj eq).1, ← (Prod.mk.inj eq).2]
    exact chosen_square u a y' h
  | none =>
    rw [h] at result
    cases k : (BlsSimpleSwu.polynomial (z*a)).sqrt with
    | none =>
      rw [k] at result
      contradiction
    | some y' =>
      rw [k] at result
      have eq : (z*a,BlsSimpleSwu.oriented u y') = (x,y) := Except.ok.inj result
      rw [← (Prod.mk.inj eq).1, ← (Prod.mk.inj eq).2]
      exact chosen_square u (z*a) y' k

theorem source_curve (u x y : Fp2) (result : simpleSwu u = .ok (x,y)) : sourceCurve x y := by
  rw [← BlsSimpleSwu.candidates_reference] at result
  exact candidates_curve _ _ _ x y result

#print axioms chosen_square
#print axioms candidates_curve
#print axioms source_curve

end Crypto.BlsHashToG2Point
