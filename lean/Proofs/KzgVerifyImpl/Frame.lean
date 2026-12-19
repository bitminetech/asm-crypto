import Proofs.KzgVerifyImpl.Slots
import Proofs.KzgVerifyImpl.Operands
import Proofs.BlsCoreVerifyPoint.Child

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Stack)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsCoreVerifyPoint (Child)

variable {l : Layout} {k : Stack} {r s : Region} {a b : Slot} {m n u : Arm64.Memory} {depth : Nat}

structure Effect (l : Layout) (k : Stack) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  frame : ∀ p, ¬l.state.Contains p → ¬l.out.Contains p → ¬k.full.Contains p →
    n.cells p = m.cells p

structure Trail (l : Layout) (k : Stack) (m n : Arm64.Memory) : Prop extends Effect l k m n where
  saved : Unchanged m n k.localFrame

structure Update (l : Layout) (k : Stack) (a : Slot) (m n : Arm64.Memory) : Prop
    extends Trail l k m n where
  keeps : ∀ b, a ≠ b → Unchanged m n (l.slot b)

theorem Effect.trans (x : Effect l k m n) (y : Effect l k n u) : Effect l k m u :=
  ⟨x.access.trans y.access,fun p w o s => (y.frame p w o s).trans (x.frame p w o s)⟩

theorem Effect.setup (x : Effect l k m n) (h : Space l k) : Unchanged m n l.key :=
  fun p hit => x.frame p (fun t => h.layout.keyState p ⟨hit,t⟩)
    (fun t => h.layout.keyOut p ⟨hit,t⟩) (fun t => h.key p ⟨t,hit⟩)

theorem Trail.refl (l : Layout) (k : Stack) (m : Arm64.Memory) : Trail l k m m :=
  ⟨⟨.refl _,fun _ _ _ _ => rfl⟩,.refl _ _⟩

theorem Trail.trans (x : Trail l k m n) (y : Trail l k n u) : Trail l k m u :=
  ⟨x.toEffect.trans y.toEffect,x.saved.trans y.saved⟩

theorem Update.child (h : Space l k) (c : Child k depth r m n)
    (sub : Within r (l.slot a)) : Update l k a m n := by
  refine ⟨⟨⟨c.access,?_⟩,?_⟩,?_⟩
  · exact fun p w _ st => c.frame p (fun hit => st (Stack.child_in h.room c.bound p hit))
      (fun hit => w (h.layout.inside a p (sub p hit)))
  · exact fun p hit => c.frame p (fun x => Stack.child_local h.room c.bound p ⟨x,hit⟩)
      (fun x => h.state p ⟨Stack.local_in h.room p hit,h.layout.inside a p (sub p x)⟩)
  · exact fun b ne => c.keeps h.room (h.saved b)
      (fun p hit => h.layout.distinct ne p ⟨sub p hit.1,hit.2⟩)

theorem Update.store (h : Space l k) (access : Retained m n)
    (f : ∀ p, ¬(l.slot a).Contains p → n.cells p = m.cells p) : Update l k a m n :=
  child h (depth := 0) (r := l.slot a) ⟨Nat.zero_le _,access,fun p _ => f p⟩ (fun _ h => h)

theorem Update.link (h : Space l k) (access : Retained m n)
    (f : ∀ p, ¬k.returnSlot.Contains p → n.cells p = m.cells p) : Update l k a m n :=
  ⟨⟨⟨access,fun p _ _ st => f p (fun x => st (Stack.link_in h.room p x))⟩,
    fun p hit => f p (fun x => Stack.link_local h.room p ⟨x,hit⟩)⟩,
   fun b _ p hit => f p (fun x => h.saved b p ⟨Stack.link_in h.room p x,hit⟩)⟩

theorem Update.trans (x : Update l k a m n) (y : Update l k a n u) : Update l k a m u :=
  ⟨x.toTrail.trans y.toTrail,fun b ne => (x.keeps b ne).trans (y.keeps b ne)⟩

theorem Trail.pair (h : Space l k) (d : depth ≤ k.depth)
    (access : Retained m n) (f : BlsPairingCheck.Preserves l.check (stackRegion k.child depth) m n) :
    Trail l k m n := by
  refine ⟨⟨access,?_⟩,?_⟩
  · intro p w o st
    apply f
    rintro (x|x|x)
    · exact o x
    · exact w (h.layout.scratch_in p x)
    · exact st (Stack.child_in h.room d p x)
  · intro p loc
    have full := Stack.local_in h.room p loc
    apply f
    rintro (x|x|x)
    · exact h.out p ⟨full,x⟩
    · exact h.state p ⟨full,h.layout.scratch_in p x⟩
    · exact Stack.child_local h.room d p ⟨x,loc⟩

#print axioms Effect.trans
#print axioms Effect.setup
#print axioms Trail.refl
#print axioms Trail.trans
#print axioms Update.child
#print axioms Update.store
#print axioms Update.link
#print axioms Update.trans
#print axioms Trail.pair

end Crypto.Kzg.VerifyImpl
