import Proofs.BlsG2Neg.Layout
import Proofs.BlsG2MulNegX.Curve
import Proofs.BlsG2Mul.Memory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Crypto.BlsG2MulNegX
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Double (pointRegion readPoint decode coordinates)
open Crypto.BlsG2Neg (pointAt)
open EthLib.Cryptography.Bls (G1 G2)

theorem pointAt_eq (m : Arm64.Memory) (p : Word) : pointAt m p = readPoint m p := by
  unfold pointAt BlsG2Neg.coordinate readPoint
  simp only [Fin.val_zero,Nat.mul_zero,BitVec.add_zero]
  rfl

theorem neg_input {m : Arm64.Memory} {p : Word} {q : G2} (h : Holds m p q) :
    BlsG2Neg.Valid (pointAt m p) := by
  rw [pointAt_eq]
  exact BlsG2Double.input_canonical ⟨p,p,p,pointRegion p⟩ m h.canonical

private theorem neg_repr (a b : BlsG2Neg.Point) (h : BlsG2Neg.EthLibResult a b) :
    (BlsG2Double.representative b.x, BlsG2Double.representative b.y, BlsG2Double.representative b.z) =
      coordinates (G1.neg (decode a)) := by
  exact h

theorem neg_output {m n : Arm64.Memory} {p u : Word} {q : G2} (h : Holds m p q)
    (r : BlsG2Neg.EthLibResult (pointAt m p) (pointAt n u)) : Holds n u (G1.neg q) := by
  rw [pointAt_eq, pointAt_eq] at r
  unfold Holds
  rw [BlsG2Double.point_value,← h.decode_eq]
  exact neg_repr _ _ r

theorem signed_result {m : Arm64.Memory} {p : G2} {u v : Word}
    (hp : BlsG2Double.onCurve p) (a : Holds m u (positive p)) (b : Holds m v (negative p)) :
    agrees p (decode (readPoint m u)) (decode (readPoint m v)) := by
  rw [a.decode_eq,b.decode_eq]
  exact reference_agrees p hp

#print axioms neg_output
#print axioms signed_result
end Crypto.BlsG2MulNegX
