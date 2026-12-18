import Proofs.BlsHashToG2.Packing

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsHashToG2

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.BlsHashToG2Point (savedAt Retained)

variable {l : Layout} {top : Address} {depth saved own gap child count : Nat}
  {m n o : Arm64.Memory} {i : Fin 4}

theorem Packing.stable (h : Packing l top depth own count m n)
    (g : Area l top depth saved own gap child)
    (r : Retained n o) (st : Same n o (stackRegion top own))
    (out : ∀ j : Fin 4, j.val < count → Same n o (chunk l.output j))
    (f : ∀ q, ¬l.out.Contains q → ¬(stackRegion top depth).Contains q → o.cells q = n.cells q) :
    Packing l top depth own count m o := by
  have same (j : Fin 4) : fieldAt o (savedAt top own) j = fieldAt n (savedAt top own) j :=
    field_keep g.valid (st.sub (fun q k => g.inside (chunk_inside g.valid j q k)))
  refine ⟨h.fits,fun j => ?_,fun j lt => ?_,fun t e => h.goal t ?_,h.access.trans r,
    fun q w a b => (f q a b).trans (h.frame q w a b)⟩
  · rw [same];exact h.valid _
  · rw [field_keep g.room.valid.output (out j lt),same];exact h.encoded j lt
  · intro j
    rw [← same]
    exact e j

theorem Packing.advance (h : Packing l top depth own i.val m n)
    (g : Area l top depth saved own gap child)
    (r : Retained n o)
    (f : ∀ q, ¬(chunk l.output i).Contains q →
      ¬(stackRegion (savedAt top (own+gap)) child).Contains q → o.cells q = n.cells q)
    (write : (fieldAt o l.output i).toList =
      BlsFpToBytes.reference (fieldAt n (savedAt top own) i)) :
    Packing l top depth own (i.val+1) m o ∧ Same n o (stackRegion top own) := by
  have v := g.room.valid.output
  have st : Same n o (stackRegion top own) := by
    intro q hit
    have bound := g.bound
    exact f q (fun k => g.room.output q ⟨g.room.sub (by omega) hit,chunk_inside v i q k⟩) (g.away hit)
  have partialResult := h.stable g r st
    (fun j lt q hit => f q (fun k => chunk_apart v lt q ⟨hit,k⟩)
      (fun a => g.room.output q ⟨g.below a,chunk_inside v j q hit⟩))
    (fun q a b => f q (fun k => a (chunk_inside v i q k)) (fun z => b (g.below z)))
  refine ⟨⟨h.fits,partialResult.valid,?_,partialResult.goal,partialResult.access,partialResult.frame⟩,st⟩
  intro j lt
  by_cases eq : j = i
  · subst j
    have same : Same n o (chunk (savedAt top own) i) :=
      st.sub (fun q k => g.inside (chunk_inside g.valid i q k))
    rw [field_keep g.valid same]
    exact write
  · exact partialResult.encoded j (by omega)

#print axioms Packing.stable
#print axioms Packing.advance

end Crypto.BlsHashToG2
