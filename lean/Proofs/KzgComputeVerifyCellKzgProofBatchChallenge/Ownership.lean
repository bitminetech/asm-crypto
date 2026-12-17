import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pointers
import Proofs.KzgComputeChallenge.Ownership

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.CellChallenge (Entry)

def ownership (b : Buffers) (stack : Region) (fixed : Region → Prop) : BorrowScope where
  shared p := (∃ r ∈ b.shared, r.Contains p) ∨ ∃ r, fixed r ∧ r.Contains p
  exclusive p := stack.Contains p ∨ b.scratch.Contains p ∨ b.output.Contains p

structure Allocation (b : Buffers) (q : Request) (stack : Region) (fixed : Region → Prop) : Prop
    extends b.Valid q where
  stackValid : stack.Valid
  stackInput : ∀ r ∈ b.shared, stack.Disjoint r
  stackStorage : stack.Disjoint b.scratch
  stackOutput : stack.Disjoint b.output
  constantsValid : ∀ r, fixed r → r.Valid
  constantsApart : ∀ r, fixed r → ∀ p, (ownership b stack fixed).exclusive p → ¬r.Contains p

variable {b : Buffers} {q : Request} {stack : Region} {fixed : Region → Prop}

theorem Allocation.apart (h : Allocation b q stack fixed) (p : Address) :
    (ownership b stack fixed).shared p → ¬(ownership b stack fixed).exclusive p := by
  rintro (⟨r,member,hit⟩ | ⟨r,member,hit⟩) owned
  · rcases owned with st | work | out
    · exact h.stackInput r member p ⟨st,hit⟩
    · exact (h.independent r member).1 p ⟨work,hit⟩
    · exact (h.independent r member).2 p ⟨out,hit⟩
  · exact h.constantsApart r member p owned hit

/-- A nested return slot, where present, is stored in the caller's frame.
It is read-only for the callee. The hash size word lies in outer scratch. -/
structure Nested (b : Buffers) (q : Request) (stack : Region) (fixed : Region → Prop)
    (frame : Region) (code : List Region) : Prop where
  valid : frame.Valid
  align : frame.base.toNat % 8 = 0
  within : ∀ p, frame.Contains p → stack.Contains p
  regions : ∀ r ∈ code, r = b.workHead q.m ∨ fixed r ∨
    (r.Valid ∧ (∀ p, r.Contains p → stack.Contains p) ∧ frame.Disjoint r)

variable {frame : Region} {code : List Region}

theorem Allocation.boundary (a : Allocation b q stack fixed)
    (child : Nested b q stack fixed frame code) : b.Boundary q.m code frame := by
  refine ⟨child.valid,child.align,?_,?_,?_⟩
  · exact fun p h => a.stackStorage p ⟨child.within p h.2,h.1⟩
  · exact fun r hr p h => a.stackInput r hr p ⟨child.within p h.1,h.2⟩
  intro r hr
  rcases child.regions r hr with head|image|⟨v,inStack,separate⟩
  · exact .inl head
  · exact .inr ⟨a.constantsValid r image,
      fun p h => a.constantsApart r image p (.inr (.inl h.1)) h.2,
      fun p h => a.constantsApart r image p (.inl (child.within p h.1)) h.2⟩
  · exact .inr ⟨v,fun p h => a.stackStorage p ⟨inStack p h.2,h.1⟩,separate⟩

theorem Buffers.Ready.hashDelegated (v : b.Ready q)
    (child : Nested b q stack fixed frame code) (es : Array Entry) (sz : es.size = q.n) :
    Delegated (ownership b stack fixed)
      (CellChallenge.scope (args := ⟨q.commitments,es⟩) (b.layout q.m es.size) code
        b.field.base ((b.work q.m q.n).base + 8#64) frame) := by
  constructor
  · rintro p ⟨r,member,hit⟩
    change r ∈ (b.layout q.m es.size).shared ++ code at member
    rw [sz] at member
    have fromScratch (localRead : r ∈ b.localReads q.m) :
        (ownership b stack fixed).protected p :=
      .inr (.inr (.inl ((v.slices (List.mem_append_left _ localRead)).2.2 p hit)))
    rcases List.mem_append.mp member with data|image
    · rcases v.reads data with loc|⟨_,_,x,hx,inside⟩
      · exact fromScratch loc
      · exact .inl (.inl ⟨x,hx,inside p hit⟩)
    rcases child.regions r image with rfl|known|⟨_,inside,_⟩
    · exact fromScratch (by simp [Buffers.localReads])
    · exact .inl (.inr ⟨r,known,hit⟩)
    · exact .inr (.inl (inside p hit))
  · rintro p ⟨r,member,hit⟩
    have equal : CellChallenge.exclusive ⟨q.commitments,es⟩ b.field.base
        ((b.work q.m q.n).base + 8#64) frame = [b.field,b.inner q.m q.n,frame] := by
      simp only [CellChallenge.exclusive,CellChallenge.Inputs.work,CellChallenge.workspace,
        sz,← Buffers.inner_base]
      rfl
    rw [equal] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact .inr (.inl ((v.inside _ (by simp)).2 p hit))
    · exact .inr (.inl ((v.slices (r := b.inner q.m q.n)
        (List.mem_append_right _ (by simp [Buffers.localWrites]))).2.2 p hit))
    · exact .inl (child.within p hit)

#print axioms Allocation.boundary
#print axioms Buffers.Ready.hashDelegated
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
