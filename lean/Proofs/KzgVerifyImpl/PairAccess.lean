import Proofs.KzgVerifyImpl.PointSteps

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (stackRegion)

def owned (l : Layout) (k : Stack) (p : Address) :=
  l.state.Contains p ∨ l.out.Contains p ∨ k.full.Contains p

structure PairAccess (l : Layout) (k : Stack) (read write : Address → Prop) : Prop where
  reads : ∀ p, owned l k p → read p
  writes : ∀ p, owned l k p → write p

variable {l : Layout} {k : Stack} {read write : Address → Prop} {depth : Nat}

theorem Space.pairing (v : Space l k) (d : depth ≤ k.depth) :
    BlsPairingCheck.Frame l.check (stackRegion k.child depth) :=
  v.layout.pairing (Stack.child_valid v.room d)
    (fun p hit => v.state p ⟨Stack.child_in v.room d p hit.1,hit.2⟩)
    (fun p hit => v.out p ⟨Stack.child_in v.room d p hit.1,hit.2⟩)

theorem Space.child_written (h : Space l k) (d : depth ≤ k.depth) (p : Address)
    (hit : BlsPairingCheck.written l.check (stackRegion k.child depth) p) : owned l k p := by
  rcases hit with v|w|s
  · exact .inr (.inl v)
  · exact .inl (h.layout.scratch_in p w)
  · exact .inr (.inr (Stack.child_in h.room d p s))

theorem PairAccess.check (g : PairAccess l k read write) (h : Space l k) (d : depth ≤ k.depth) :
    BlsPairingCheck.Access l.check (stackRegion k.child depth) read write := by
  refine ⟨h.pairing d,?_,fun p hit => g.writes p (h.child_written d p hit)⟩
  rintro p (input|written)
  · exact g.reads p (.inl (h.layout.check_in p input))
  · exact g.reads p (h.child_written d p written)

theorem Space.safe_link (h : Space l k) (d : depth ≤ k.depth) (p : Address)
    (hit : k.returnSlot.Contains p) :
    ¬BlsPairingCheck.written l.check (stackRegion k.child depth) p := by
  have parent := Stack.link_in h.room p hit
  rintro (v|w|s)
  · exact h.out p ⟨parent,v⟩
  · exact h.state p ⟨parent,h.layout.scratch_in p w⟩
  · exact Stack.child_link h.room d p ⟨s,hit⟩

#print axioms Space.pairing
#print axioms Space.child_written
#print axioms PairAccess.check
#print axioms Space.safe_link

end Crypto.Kzg.VerifyImpl
