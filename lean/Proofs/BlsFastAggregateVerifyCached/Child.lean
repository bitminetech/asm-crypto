import Proofs.BlsFastAggregateVerifyCached.Pushed

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Retained Input)
open Crypto.BlsG1Double (pointValue pointRegion)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlices_disjoint)
open EthLib.Cryptography.Bls.Signatures (DST)
open EthLib.Cryptography.Bls (G1 Fp)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m u n : Arm64.Memory} {keys : KeyTable} {old : Cache} {p : G1 Fp} {i : Nat}

/-- The validator and affine adder may write their own stack and the
    temporary point. Neither operation overwrites the running sum. -/
structure Child (k : Stack) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  outside : ∀ x, ¬(stackRegion k.child k.depth).Contains x → ¬(temporary k).Contains x →
    n.cells x = m.cells x

theorem Child.of_depth {len : Nat} (fit : len ≤ k.depth) (h : k.fits) (a : Retained m n)
    (outside : ∀ x, ¬(stackRegion k.child len).Contains x → ¬(temporary k).Contains x →
      n.cells x = m.cells x) : Child k m n := by
  refine ⟨a,fun x hx => outside x fun hit => hx ?_⟩
  have room := Stack.available h
  have e := Stack.child_in (s := ⟨k.child,0,0,k.depth⟩) (by simpa [Stack.fits,Stack.size] using room) (len := len) fit
  simpa [Stack.child,Stack.body,Stack.full,Stack.size] using
    e x (by simpa [Stack.child,Stack.body] using hit)

variable (v : Space l k msg dst)
include v

theorem Child.frame (r : Child k u n) : Frame k u n :=
  ⟨r.access,fun x hx => r.outside x
    (fun hit => hx (Stack.child_in v.room (Nat.le_refl _) x hit))
    (fun hit => hx (Stack.local_in v.room x (v.temp.2 x hit)))⟩

theorem Space.acc_temp : (pointRegion k.body).Disjoint (temporary k) := by
  have e := regionSlices_disjoint k.localFrame 0 144 144 144 v.local_valid (by decide) v.localRoom
  change (⟨k.body + 0#64,144⟩ : Region).Disjoint (temporary k) at e
  rw [BitVec.add_zero] at e
  exact e

theorem Child.local (r : Child k u n) (x : Address) (hit : k.localFrame.Contains x)
    (away : ¬(temporary k).Contains x) : n.cells x = u.cells x :=
  r.outside x (fun h => Stack.child_local v.room (Nat.le_refl _) x ⟨h,hit⟩) away

theorem Child.preserve (r : Child k u n) (d : SumState l k m keys old p u) :
    SumState l k m keys old p n := by
  have f := r.frame v
  refine ⟨?_,f.preserved v d.table,(f.output v).trans d.zero,d.effect.trans (f.effect l)⟩
  exact (BlsAggregateKeys.point_agrees _ _ _ v.acc
    (fun x hit => r.local v x (v.point_in x hit) (fun w => v.acc_temp x ⟨hit,w⟩))).trans d.acc

#print axioms Child.of_depth
#print axioms Child.frame
#print axioms Space.acc_temp
#print axioms Child.local
#print axioms Child.preserve

end Crypto.BlsFastAggregateVerifyCached
