import Proofs.KzgBatchImages.Workspace

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Kzg.BatchImages.Workspace (Ready slot Usable)

/-- Input begins at the list payload specified by the header's offset field. -/
structure PointRow where
  proof : Bool
  input : Region
  scratch : Region
  capacity : Nat
  count : Nat
  index : Nat

namespace PointRow

def offset (r : PointRow) := 532480 + if r.proof then 144*r.count else 0
def source (r : PointRow) := regionSlice r.input (48*r.index) 48
def array (r : PointRow) := slot r.scratch r.offset (144*r.count)
def output (r : PointRow) := slot r.scratch (r.offset + 144*r.index) 144

structure Valid (r : PointRow) : Prop where
  ready : Ready r.scratch r.capacity r.count
  range : r.index < r.count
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
    BitVec.ofNat 64 r.index * 144#64 + r.array.base = r.output.base := by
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
    Usable r.scratch (r.offset + 144*r.index) 144 := by
  have := h.ready.space
  have := h.range
  apply h.ready.usable <;> unfold offset <;> split <;> omega

theorem Valid.disjoint (h : r.Valid) : r.source.Disjoint r.output :=
  fun x hit => h.separate x ⟨h.source_info.2.2 x hit.1,h.buffer.inside x hit.2⟩

theorem Valid.earlier (h : r.Valid) {j : Nat} (lt : j < r.index) :
    ({r with index := j} : PointRow).output.Disjoint r.output := by
  have := h.ready.space
  have := h.range
  unfold output offset
  dsimp only
  apply h.ready.separate <;> split <;> omega

theorem Valid.other (h : r.Valid) {j : Nat} (lt : j < r.count) :
    r.output.Disjoint ({r with proof := !r.proof, index := j} : PointRow).output := by
  have := h.ready.space
  have := h.range
  cases eq : r.proof
  · simp only [output,offset,eq,Bool.not_false,if_true,Bool.false_eq_true,if_false]
    exact h.ready.separate (by omega) (by omega)
  · simp only [output,offset,eq,Bool.not_true,if_true,Bool.false_eq_true,if_false]
    apply show ∀ {a b : Region}, a.Disjoint b → b.Disjoint a from fun d x hit => d x hit.symm
    exact h.ready.separate (by omega) (by omega)

#print axioms source_base
#print axioms output_base
#print axioms Valid.source_info
#print axioms Valid.buffer
#print axioms Valid.disjoint
#print axioms Valid.earlier
#print axioms Valid.other
end PointRow
end Crypto.Kzg.VerifyBlobKzgProofBatch
