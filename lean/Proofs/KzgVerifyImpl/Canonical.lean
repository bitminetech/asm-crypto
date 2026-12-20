import Proofs.KzgVerifyImpl.NegStep

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.BlsMillerLoop (Within Stack)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.BlsCoreVerifyPoint (Child)

variable {l : Layout} {k : Stack} {r : Region} {m n : Arm64.Memory} {arg : Input} {depth : Nat}

def canonAfter (late : Bool) : Phase := if late then .canonZ else .canonY

theorem Layout.Valid.scalarSpace (v : l.Valid) :
    (⟨l.scalar,32⟩ : Region).Valid ∧ Within ⟨l.scalar,32⟩ (l.slot .scalar) :=
  v.headSlot .scalar 32 (by decide)

theorem Layout.Valid.canonSeparate (v : l.Valid) :
    (⟨l.scalar,32⟩ : Region).Disjoint ⟨l.work,32⟩ :=
  fun p h => v.distinct (show Slot.scalar ≠ Slot.work by decide) p
    ⟨v.scalarSpace.2 p h.1,v.negSpace.2 p h.2⟩

theorem childSpan (v : k.fits) (fit : depth ≤ k.depth) :
    let r : Region := ⟨(stackRegion k.child depth).base,depth+k.link⟩
    r.Valid ∧ Within r k.full := by
  have bound : k.depth - depth + (depth+k.link) ≤ k.full.bytes := by
    change _ ≤ k.size
    unfold Stack.size
    omega
  have eq : regionSlice k.full (k.depth-depth) (depth+k.link) =
      (⟨(stackRegion k.child depth).base,depth+k.link⟩ : Region) := by
    have prior := congrArg Region.base (Stack.slice_child fit)
    exact congrArg (fun p => (⟨p,depth+k.link⟩ : Region)) prior
  dsimp only
  rw [← eq]
  exact ⟨regionSlice_valid _ _ _ (Stack.valid v) bound,regionSlice_inside _ _ _ (Stack.valid v) bound⟩

theorem Space.stackSlice (s : Space l k) (sub : Within r k.full)
    (a : Slot) {u : Region} (inside : Within u (l.slot a)) : r.Disjoint u :=
  fun p h => s.saved a p ⟨sub p h.1,inside p h.2⟩

theorem canonAdvance {late : Bool} (s : Space l k) (h : Data l m arg (negAfter late))
    (c : Child k depth ⟨l.scalar,32⟩ m n)
    (out : field n l.scalar = FrCanonical.referenceBytes (field m l.work)) :
    Trail l k m n ∧ Data l n arg (canonAfter late) := by
  have u := Update.child s c s.layout.scalarSpace.2
  refine ⟨u.toTrail,?_⟩
  cases late
  · change AfterNegY l m arg at h
    exact h.advance s u (h.residue.canon out)
  · change AfterNegZ l m arg at h
    exact h.advance s u (h.residue.canon out)

#print axioms Layout.Valid.scalarSpace
#print axioms Layout.Valid.canonSeparate
#print axioms childSpan
#print axioms Space.stackSlice
#print axioms canonAdvance

end Crypto.Kzg.VerifyImpl
