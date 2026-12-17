import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Ownership

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Arm64 (Memory)

namespace Buffers
variable {b : Buffers} {q : Request} {m n : Memory} {r : Region}

/-- Independent of the verdict, a validation call may overwrite the point
or the 64 field elements, never the request or the commitment table. -/
structure Temporary (b : Buffers) (q : Request) (r : Region) : Prop where
  valid : r.Valid
  aligned : r.base.toNat % 8 = 0
  inside : ∀ p, r.Contains p → b.scratch.Contains p
  request : r.Disjoint b.request
  table : r.Disjoint (b.table q.m)

theorem Ready.temporary (h : b.Ready q) (which : r = b.point ∨ r = b.values) :
    b.Temporary q r := by
  have fit := workspace_fits q _ h.capacity
  unfold CellChallenge.scratchBytes at fit
  have align := h.scratchAligned
  have both := h.inside r (by rcases which with rfl|rfl <;> simp)
  refine ⟨both.1,?_,both.2,?_,?_⟩
  · rcases which with rfl|rfl <;>
      simp only [point,values,regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega
  · rcases which with rfl|rfl <;> exact fun p hp =>
      regionSlices_disjoint _ _ _ _ _ h.scratch (by omega) (by omega) p hp.symm
  · rcases which with rfl|rfl <;>
      exact regionSlices_disjoint _ _ _ _ _ h.scratch (by omega) (by omega)

theorem Built.transport {k : Nat} (a : b.Built q m k) (v : b.Ready q)
    (header : Same m n b.request) (table : Same m n (b.table q.m)) : b.Built q n k := by
  constructor
  · intro i
    exact (header.word (v.inside _ (by simp)).1 (8 * i.val) (by change _ ≤ 56;omega)).trans (a.header i)
  · intro i lt
    exact (table.word (v.inside _ (by simp)).1 (8 * i.val)
      (by change _ ≤ 8 * q.m;omega)).trans (a.entries i lt)

structure Stable (b : Buffers) (q : Request) (m n : Memory) : Prop where
  inputs : b.InputsKept m n
  request : Same m n b.request
  table : Same m n (b.table q.m)
  output : Same m n b.output

theorem Stable.transport (h : b.Stable q m n) (v : b.Ready q) (raw : b.Payload q m) :
    b.Payload q n ∧ (∀ k, b.Built q m k → b.Built q n k) ∧ (b.Prepared q m → b.Prepared q n) :=
  ⟨raw.transport v.toValid h.inputs,fun _ a => a.transport v h.request h.table,
    fun a => a.transport v h.request h.table⟩
end Buffers

variable {b : Buffers} {q : Request} {m n : Memory} {temp frame stack : Region}
  {fixed : Region → Prop}

theorem Allocation.stable (a : Allocation b q stack fixed)
    (sub : ∀ p, frame.Contains p → stack.Contains p)
    (t : b.Temporary q temp)
    (kept : ∀ p, (ownership b stack fixed).protected p →
      ¬(frame.Contains p ∨ temp.Contains p) → n.cells p = m.cells p)
    (ready : b.Ready q) : b.Stable q m n := by
  have work (r : Region) (contains : ∀ p, r.Contains p → b.scratch.Contains p)
      (apart : temp.Disjoint r) : Same m n r := by
    intro p hit
    have inside := contains p hit
    refine kept p (.inr (.inr (.inl inside))) ?_
    rintro (f|w)
    · exact a.stackStorage p ⟨sub p f,inside⟩
    · exact apart p ⟨w,hit⟩
  refine ⟨?_,work b.request (ready.inside _ (by simp)).2 t.request,
    work (b.table q.m) (ready.inside _ (by simp)).2 t.table,?_⟩
  · intro r member p hit
    have shared : (ownership b stack fixed).shared p := .inl ⟨r,member,hit⟩
    apply kept p (.inl shared)
    rintro (f|w)
    · exact a.apart p shared (.inl (sub p f))
    · exact a.apart p shared (.inr (.inl (t.inside p w)))
  · intro p hit
    apply kept p (.inr (.inr (.inr hit)))
    rintro (f|w)
    · exact a.stackOutput p ⟨sub p f,hit⟩
    · exact a.separate p ⟨t.inside p w,hit⟩

#print axioms Buffers.Ready.temporary
#print axioms Buffers.Stable.transport
#print axioms Allocation.stable
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
