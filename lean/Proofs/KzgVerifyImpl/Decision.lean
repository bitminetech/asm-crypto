import Proofs.KzgVerifyImpl.Operands
import Proofs.BlsCoreVerifyPoint.ExactOutput
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.BlsG2Double (readPoint point_value)
open Crypto.BlsHashToG2Point (equal_coordinate)
open EthLib.Cryptography.Bls (G1 G2 Fp)

variable {l : Layout} {m n : Arm64.Memory} {p : Word} {a : Input}

theorem same_twist {q : G2} (x : BlsG2Mul.Holds m p q) (y : BlsG2Mul.Holds n p q) :
    readPoint m p = readPoint n p := by
  unfold BlsG2Mul.Holds at x y
  have v := x.trans y.symm
  rw [point_value,point_value] at v
  obtain ⟨u,w,z⟩ := Prod.mk.inj v |>.imp_right Prod.mk.inj
  have h := congr (congr (congrArg BlsG2Neg.Point.mk (equal_coordinate u)) (equal_coordinate w))
    (equal_coordinate z)
  exact h

theorem Holds.same {g : G1 Fp} (x : Holds m p g) (y : Holds n p g) :
    BlsG1Double.readPoint m p = BlsG1Double.readPoint n p :=
  (BlsAggregateKeys.exact_point x).trans (BlsAggregateKeys.exact_point y).symm

theorem Ready.same (x : Ready l m a) (y : Ready l n a) : packet l m = packet l n := by
  simp only [packet,BlsPairingCheck.readPair,l.h_offset,l.q_offset,
    x.delta.same y.delta,x.proof.same y.proof,same_twist x.neg y.neg,
    same_twist x.difference y.difference]

def Result (l : Layout) (m : Arm64.Memory) (a : Input) := m.read64 l.valid = verdict a

theorem Ready.result (h : Ready l m a) (hc : BlsG1Double.onCurve a.commitment)
    (hs : BlsG2Double.onCurve a.setup)
    (out : n.read64 l.valid = if BlsPairingCheck.reference (packet l m) then 1 else 0) :
    Result l n a := by
  rw [h.agreement hc hs] at out
  exact out

theorem Result.keep (h : Result l m a) (v : l.Valid) (same : Unchanged m n l.out) :
    Result l n a :=
  (BlsPairingCheck.keep_word same v.out).trans h

#print axioms same_twist
#print axioms Holds.same
#print axioms Ready.same
#print axioms Ready.result
#print axioms Result.keep

end Crypto.Kzg.VerifyImpl
