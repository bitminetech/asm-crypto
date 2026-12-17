import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Validation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.CellChallenge (RequestLayout workExtent)

def workHead (b : Buffers) (m : Nat) := regionSlice b.scratch (2296+8*m) 8
def inner (b : Buffers) (m n : Nat) :=
  regionSlice b.scratch (2296+8*m+8) (workExtent m n)

theorem inner_base (b : Buffers) (m n : Nat) :
    (b.inner m n).base = (b.work m n).base + 8#64 := by
  simp only [inner,work,regionSlice,BitVec.ofNat_add,BitVec.add_assoc]

/-- The hash reads the request, the pointer table and the internal capacity
word in scratch. Its two writable slices are disjoint from all three. -/
def localReads (b : Buffers) (m : Nat) := [b.request,b.table m,b.workHead m]
def localWrites (b : Buffers) (m n : Nat) := [b.field,b.inner m n]

variable {b : Buffers} {q : Request} {r : Region}

theorem Ready.slices (h : b.Ready q)
    (hit : r ∈ b.localReads q.m ++ b.localWrites q.m q.n) :
    r.Valid ∧ r.base.toNat % 8 = 0 ∧ ∀ p, r.Contains p → b.scratch.Contains p := by
  have fit := workspace_fits q _ h.capacity
  unfold CellChallenge.scratchBytes at fit
  have align := h.scratchAligned
  simp only [localReads,localWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with (rfl|rfl|rfl)|(rfl|rfl) <;>
    refine ⟨regionSlice_valid _ _ _ h.scratch (by omega),?_,
      regionSlice_inside _ _ _ h.scratch (by omega)⟩ <;>
    simp only [request,table,workHead,field,inner,regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem Ready.apart (h : b.Ready q) {w : Region}
    (wh : w ∈ b.localWrites q.m q.n) (rh : r ∈ b.localReads q.m) : w.Disjoint r := by
  have fit := workspace_fits q _ h.capacity
  unfold CellChallenge.scratchBytes at fit
  simp only [localReads,localWrites,List.mem_cons,List.not_mem_nil,or_false] at wh rh
  rcases wh with rfl|rfl <;> rcases rh with rfl|rfl|rfl
  all_goals first
    | exact regionSlices_disjoint _ _ _ _ _ h.scratch (by omega) (by omega)
    | exact fun p hp => regionSlices_disjoint _ _ _ _ _ h.scratch (by omega) (by omega) p hp.symm

theorem Ready.both (h : b.Ready q) : b.field.Disjoint (b.inner q.m q.n) := by
  have fit := workspace_fits q _ h.capacity
  unfold CellChallenge.scratchBytes at fit
  exact regionSlices_disjoint _ _ _ _ _ h.scratch (by omega) (by omega)

def FromInput (b : Buffers) (r : Region) : Prop :=
  r.Valid ∧ r.base.toNat % 8 = 0 ∧
  ∃ s ∈ b.shared, ∀ p, r.Contains p → s.Contains p

theorem from_payload {l : ListBuffer} {w n : Nat} (v : l.Valid w n)
    (read : l.region ∈ b.shared) : b.FromInput (l.payload w n) :=
  ⟨v.validData,v.alignedData,_,read,v.inside⟩

theorem Ready.reads (h : b.Ready q) (hit : r ∈ (b.layout q.m q.n).shared) :
    r ∈ b.localReads q.m ∨ b.FromInput r := by
  have ⟨ci,cells,proofs⟩ := h.lengths
  simp only [RequestLayout.shared,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with (rfl|rfl|rfl|rfl|rfl|rfl)|more
  · exact .inl (.head _)
  · exact .inl (.tail _ (.head _))
  · exact .inr (from_payload h.commitmentIndices (by simp [shared]))
  · exact .inr (from_payload (ci ▸ h.cellIndices : b.cellIndices.Valid 8 q.n) (by simp [shared]))
  · exact .inr (from_payload (cells ▸ h.cells : b.cells.Valid 2048 q.n) (by simp [shared]))
  · exact .inr (from_payload (proofs ▸ h.proofs : b.proofs.Valid 48 q.n) (by simp [shared]))
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp more
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    have idx : i < q.m := by simpa using hi
    have eq : (b.commitments.item 48 i).base = p := by simpa [layout] using he
    rw [← eq]
    exact .inr ⟨h.commitments.validItem idx,h.commitments.alignedItem (by decide) idx,
      b.commitments.region,by simp [shared],h.commitments.item_inside idx⟩

#print axioms Ready.reads
#print axioms Ready.apart
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers
