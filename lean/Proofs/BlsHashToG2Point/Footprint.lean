import Proofs.BlsHashToG2Point.Access
import Proofs.BlsHashToG2Point.ClearSpace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG2Double (pointRegion)

/-- Before the last call any separate point output retains its original bytes.
    At the success epilogue, only the point may have been added to the write set. -/
structure Footprint (l : Layout) (top : Address) (depth : Nat) (initial current : Arm64.Memory)
    (i : Phase) : Prop where
  access : Retained initial current
  frame : ∀ p, ¬l.work.Contains p → ¬(stackRegion top depth).Contains p →
    (i = .success → ¬(pointRegion l.point).Contains p) → current.cells p = initial.cells p

variable {l : Layout} {top p : Address} {depth : Nat} {m n o : Arm64.Memory} {i : Phase}

theorem Footprint.start (m : Arm64.Memory) : Footprint l top depth m m .field0 :=
  ⟨.refl _,fun _ _ _ _ => rfl⟩

theorem Footprint.outside (h : Footprint l top depth m n i) (p : Address)
    (work : ¬l.buffer p) (stack : ¬(stackRegion top depth).Contains p) : n.cells p = m.cells p :=
  h.frame p (fun x => work (.inl x)) stack (fun _ x => work (.inr x))

theorem Footprint.push (h : Footprint l top depth m n i)
    (access : Retained n o)
    (frame : ∀ p, ¬(stackRegion top depth).Contains p → o.cells p = n.cells p) :
    Footprint l top depth m o i :=
  ⟨h.access.trans access,fun p x y z => (frame p y).trans (h.frame p x y z)⟩

theorem Footprint.advance (h : Footprint l top depth m n i) (active : 0 < i.remaining)
    (access : Retained n o)
    (frame : ∀ p, ¬l.work.Contains p → ¬(stackRegion top depth).Contains p →
      (i = .clear → ¬(pointRegion l.point).Contains p) → o.cells p = n.cells p) :
    Footprint l top depth m o (i.advance l) := by
  refine ⟨h.access.trans access,fun p x y z => (frame p x y ?_).trans (h.frame p x y ?_)⟩
  · intro clear
    subst i
    exact z rfl
  · intro success
    subst i
    exact False.elim ((Nat.lt_irrefl 0) active)

theorem Phase.on_failure {code : Address} (h : i.Branch l code)
    (active : 0 < i.remaining) (failure : i.advance l = .failure) : code = 10#64 := by
  cases i <;> try exact False.elim ((Nat.lt_irrefl 0) active)
  all_goals simp only [Phase.advance,Phase.Branch] at failure h
  all_goals try contradiction
  all_goals split at failure <;> simp_all

#print axioms Footprint.start
#print axioms Footprint.outside
#print axioms Footprint.push
#print axioms Footprint.advance
#print axioms Phase.on_failure

end Crypto.BlsHashToG2Point
