import Proofs.BlsMillerLoop.Dispatch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMiller (Layout Copied)
open Crypto.HMACSHA256 (stackRegion)

structure Impact (b : Buffers) (k : Stack) (m n : Arm64.Memory) : Prop where
  outside : ∀ p, ¬written b k.full p → n.cells p = m.cells p
  saved : Unchanged m n k.localFrame

structure FieldEffect (b : Buffers) (k : Stack) (m n : Arm64.Memory) : Prop extends Impact b k m n where
  entries : Unchanged m n b.entries
  output : Unchanged m n b.output

structure CopyBack (b : Buffers) (src : Word) (m n : Arm64.Memory) : Prop where
  value : Copied m n src b.f 72
  outside : ∀ p, ¬b.output.Contains p → n.cells p = m.cells p

variable {b : Buffers} {k : Stack} {m n t : Arm64.Memory} {i own len : Nat} {l : Layout}
  {src : Word} {dest : Region}

theorem Impact.refl (b : Buffers) (k : Stack) (m : Arm64.Memory) : Impact b k m m :=
  ⟨fun _ _ => rfl,Unchanged.refl _ _⟩

theorem Impact.trans (x : Impact b k m n) (y : Impact b k n t) : Impact b k m t :=
  ⟨fun p h => (y.outside p h).trans (x.outside p h),x.saved.trans y.saved⟩

theorem Dispatch.impact (d : Dispatch k m n) (fits : k.fits) : Impact b k m n :=
  ⟨fun p h => d p (fun hit => h (.inr (.inr (.inl (Stack.link_in fits p hit))))),
    d.localFrame fits⟩

theorem AtRow.impact (a : AtRow b i l) (fits : k.fits) (frame : Frame b k.full)
    (loc : l.stack own = stackRegion k.child len) (room : len ≤ k.depth)
    (kept : ∀ p, ¬BlsMiller.owned l own p → n.cells p = m.cells p) : Impact b k m n := by
  have inside : Within (l.stack own) k.full := loc.symm ▸ Stack.child_in fits room
  refine ⟨fun p h => kept p (fun hit => h (a.owned inside hit)),?_⟩
  intro p localHit
  apply kept
  rintro (point|line|stk)
  · exact frame.entries p ⟨Stack.local_in fits p localHit,a.state_in frame.buffers p point⟩
  · exact frame.scratch p ⟨Stack.local_in fits p localHit,a.line_in p line⟩
  · rw [loc] at stk
    exact Stack.child_local fits room p ⟨stk,localHit⟩

theorem field_effect (fits : k.fits) (frame : Frame b k.full) (incl : Within dest b.scratch)
    (room : len ≤ k.depth)
    (kept : ∀ p, ¬dest.Contains p → ¬(stackRegion k.child len).Contains p →
      n.cells p = m.cells p) : FieldEffect b k m n := by
  have sub := Stack.child_in fits room
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact fun p h => kept p (fun hit => h (.inr (.inl (incl p hit))))
      (fun hit => h (.inr (.inr (.inl (sub p hit)))))
  · exact fun p h => kept p (fun hit => frame.scratch p ⟨Stack.local_in fits p h,incl p hit⟩)
      (fun hit => Stack.child_local fits room p ⟨hit,h⟩)
  · exact fun p h => kept p (fun hit => frame.buffers.entriesScratch p ⟨h,incl p hit⟩)
      (fun hit => frame.entries p ⟨sub p hit,h⟩)
  · exact fun p h => kept p (fun hit => frame.buffers.outputScratch p ⟨h,incl p hit⟩)
      (fun hit => frame.output p ⟨sub p hit,h⟩)

theorem CopyBack.impact (c : CopyBack b src m n) (fits : k.fits) (frame : Frame b k.full) :
    Impact b k m n :=
  ⟨fun p h => c.outside p (fun hit => h (.inl hit)),
    fun p hit => c.outside p (fun output => frame.output p ⟨Stack.local_in fits p hit,output⟩)⟩

theorem CopyBack.entries (c : CopyBack b src m n) (v : b.Valid) : Unchanged m n b.entries :=
  fun p hit => c.outside p (fun output => v.outputEntries p ⟨output,hit⟩)

theorem FieldEffect.copy (a : FieldEffect b k m n) (c : CopyBack b src n t)
    (fits : k.fits) (frame : Frame b k.full) : Impact b k m t ∧ Unchanged m t b.entries :=
  ⟨a.toImpact.trans (c.impact fits frame),a.entries.trans (c.entries frame.buffers)⟩

#print axioms Impact.refl
#print axioms Impact.trans
#print axioms Dispatch.impact
#print axioms AtRow.impact
#print axioms field_effect
#print axioms CopyBack.impact
#print axioms CopyBack.entries
#print axioms FieldEffect.copy

end Crypto.BlsMillerLoop
