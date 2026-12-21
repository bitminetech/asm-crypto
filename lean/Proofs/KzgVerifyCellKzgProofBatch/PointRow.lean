import Proofs.KzgVerifyCellKzgProofBatch.Columns

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Kzg.BatchImages.Workspace (slot Usable)

/-- Input begins at the list payload specified by the header's offset field. -/
structure PointRow where
  proof : Bool
  input : Region
  scratch : Region
  capacity : Nat
  count : Nat
  index : Nat
  /-- The commitment loop overwrites the next free slot after a duplicate. -/
  destination : Nat

namespace PointRow

def offset (r : PointRow) := 278528 + 16*r.count + if r.proof then 144*r.count else 0
def source (r : PointRow) := regionSlice r.input (48*r.index) 48
def array (r : PointRow) := slot r.scratch r.offset (144*r.count)
def output (r : PointRow) := slot r.scratch (r.offset + 144*r.destination) 144

structure Valid (r : PointRow) : Prop where
  ready : BatchImages.Workspace.Ready r.scratch r.capacity r.count
  range : r.index < r.count
  kept : r.destination ≤ r.index
  size : 48*r.count ≤ r.input.bytes
  inputValid : r.input.Valid
  aligned : r.input.base.toNat % 8 = 0
  separate : r.input.Disjoint r.scratch

variable {r : PointRow}

theorem source_base (r : PointRow) :
    BitVec.ofNat 64 r.index * 48#64 + r.input.base = r.source.base := by
  change _ = r.input.base + BitVec.ofNat 64 (48*r.index)
  rw [BitVec.ofNat_mul,BitVec.add_comm,BitVec.mul_comm]

theorem output_base (r : PointRow) :
    BitVec.ofNat 64 r.destination * 144#64 + r.array.base = r.output.base := by
  unfold array output slot regionSlice
  dsimp only
  rw [← Nat.add_assoc, BitVec.ofNat_add (8 + _), BitVec.ofNat_mul, ← BitVec.add_assoc,
    BitVec.add_comm,BitVec.mul_comm]
  bv_omega

theorem Valid.source_info (h : r.Valid) :
    r.source.Valid ∧ r.source.base.toNat % 8 = 0 ∧ ∀ p, r.source.Contains p → r.input.Contains p := by
  have fits : 48*r.index + 48 ≤ r.input.bytes := by have := h.range; have := h.size; omega
  refine ⟨regionSlice_valid _ _ _ h.inputValid fits,?_,regionSlice_inside _ _ _ h.inputValid fits⟩
  have := h.aligned
  simp only [source,regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Valid.buffer (h : r.Valid) :
    Usable r.scratch (r.offset + 144*r.destination) 144 := by
  have := h.ready.space
  have := h.range
  have := h.kept
  apply h.ready.usable <;> unfold offset <;> split <;> omega

theorem Valid.disjoint (h : r.Valid) : r.source.Disjoint r.output :=
  fun x hit => h.separate x ⟨h.source_info.2.2 x hit.1,h.buffer.inside x hit.2⟩

theorem Valid.earlier (h : r.Valid) {j : Nat} (lt : j < r.destination) :
    ({r with destination := j} : PointRow).output.Disjoint r.output := by
  have := h.ready.space
  have := h.range
  have := h.kept
  unfold output offset
  dsimp only
  apply h.ready.separate <;> split <;> omega

theorem Valid.other (h : r.Valid) {j : Nat} (lt : j < r.count) :
    r.output.Disjoint ({r with proof := !r.proof, destination := j} : PointRow).output := by
  have := h.ready.space
  have := h.range
  have := h.kept
  cases eq : r.proof
  · simp only [output,offset,eq,Bool.not_false,if_true,Bool.false_eq_true,if_false]
    exact h.ready.separate (by omega) (by omega)
  · simp only [output,offset,eq,Bool.not_true,if_true,Bool.false_eq_true,if_false]
    apply show ∀ {a b : Region}, a.Disjoint b → b.Disjoint a from fun d x hit => d x hit.symm
    exact h.ready.separate (by omega) (by omega)

def make (l : Layout) (v : Input) (proof : Bool) (k m : Nat) : PointRow :=
  ⟨proof,if proof then l.proofs.payload 48 v.proofs.size
    else l.commitments.payload 48 v.commitments.size,
    l.scratch v,v.capacity,v.commitments.size,k,if proof then k else m⟩

theorem make_valid {l : Layout} {v : Input} (layout : l.Valid v) (ok : Ready v)
    (proof : Bool) {k m : Nat} (row : k < v.commitments.size) (le : m ≤ k) :
    (make l v proof k m).Valid := by
  refine ⟨⟨layout.storage,layout.workAligned,Nat.le_refl _,ok.space⟩,row,?_,?_,?_,?_,?_⟩
  · cases proof
    · exact le
    · exact Nat.le_refl _
  · cases proof
    · exact Nat.le_refl _
    · change 48*v.commitments.size ≤ 48*v.proofs.size
      rw [ok.proofs]
  · cases proof
    · exact layout.commitments.payload
    · exact layout.proofs.payload
  · cases proof
    · exact layout.commitments.alignment
    · exact layout.proofs.alignment
  · cases proof
    · exact layout.commitments.separate (layout.stable .commitments).1
    · exact layout.proofs.separate (layout.stable .proofs).1

theorem make_array (l : Layout) (v : Input) (proof : Bool) (k m : Nat) :
    (make l v proof k m).array = Columns.area l v (if proof then 3 else 2) := by
  cases proof <;> simp only [make,array,offset,Columns.area,Columns.offset,Columns.bytes,
    Bool.false_eq_true,if_false,if_true]
  all_goals
    congr 1
    omega

#print axioms make_valid
#print axioms make_array
#print axioms source_base
#print axioms output_base
#print axioms Valid.source_info
#print axioms Valid.buffer
#print axioms Valid.disjoint
#print axioms Valid.earlier
#print axioms Valid.other
end PointRow
end Crypto.Kzg.VerifyCellKzgProofBatch
