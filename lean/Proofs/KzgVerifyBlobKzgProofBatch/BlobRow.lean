import Proofs.KzgBatchImages.Workspace
import Proofs.KzgVerifyBlobKzgProofBatch.PointRow

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Kzg.BatchImages.Workspace (Ready Usable slot)

structure BlobRow where
  input : Region
  scratch : Region
  capacity : Nat
  count : Nat
  index : Nat

namespace BlobRow

def source (r : BlobRow) := regionSlice r.input (131072*r.index) 131072
def poly (r : BlobRow) := slot r.scratch 0 131072
def temp (r : BlobRow) := slot r.scratch 131072 393216
def z (r : BlobRow) := slot r.scratch (532480 + 288*r.count + 32*r.index) 32
def y (r : BlobRow) := slot r.scratch (532480 + 320*r.count + 32*r.index) 32
def point (r : BlobRow) (payload : Region) (proof : Bool) : PointRow :=
  ⟨proof,payload,r.scratch,r.capacity,r.count,r.index⟩

structure Valid (r : BlobRow) : Prop where
  ready : Ready r.scratch r.capacity r.count
  range : r.index < r.count
  size : 131072*r.count ≤ r.input.bytes
  inputValid : r.input.Valid
  separate : r.input.Disjoint r.scratch

variable {r : BlobRow}

theorem source_base (r : BlobRow) :
    r.input.base + (BitVec.ofNat 64 r.index <<< 17) = r.source.base := by
  change _ = r.input.base + BitVec.ofNat 64 (131072*r.index)
  rw [BitVec.ofNat_mul]
  bv_omega

theorem Valid.slice (h : r.Valid) :
    r.source.Valid ∧ ∀ p, r.source.Contains p → r.input.Contains p := by
  have fits : 131072*r.index + 131072 ≤ r.input.bytes := by have := h.range; have := h.size; omega
  exact ⟨regionSlice_valid _ _ _ h.inputValid fits, regionSlice_inside _ _ _ h.inputValid fits⟩

theorem Valid.buffer (h : r.Valid) : Usable r.scratch 0 131072 := by
  have := h.ready.space
  exact h.ready.usable _ _ rfl (by omega)

theorem Valid.disjoint (h : r.Valid) : r.poly.Disjoint r.source :=
  fun x hit => h.separate x ⟨h.slice.2 x hit.2,h.buffer.inside x hit.1⟩

theorem Valid.work (h : r.Valid) :
    Usable r.scratch 131072 393216 ∧
    Usable r.scratch (532480 + 288*r.count + 32*r.index) 32 ∧
    Usable r.scratch (532480 + 320*r.count + 32*r.index) 32 ∧
    r.poly.Disjoint r.temp ∧ r.temp.Disjoint r.z ∧ r.temp.Disjoint r.y ∧ r.z.Disjoint r.y := by
  have := h.ready.space
  have := h.range
  unfold poly temp z y
  repeat' apply And.intro
  all_goals first | exact h.ready.usable _ _ (by omega) (by omega) | exact h.ready.separate (by omega) (by omega)

theorem Valid.before (h : r.Valid) (payload : Region) (proof : Bool) :
    r.poly.Disjoint (r.point payload proof).output ∧
    r.temp.Disjoint (r.point payload proof).output ∧
    (r.point payload proof).output.Disjoint r.z ∧
    (r.point payload proof).output.Disjoint r.y := by
  have := h.ready.space
  have := h.range
  cases proof <;> simp only [poly,temp,point,PointRow.output,PointRow.offset,z,y,
    Bool.false_eq_true,if_false,if_true]
  all_goals repeat' apply And.intro
  all_goals exact h.ready.separate (by omega) (by omega)

#print axioms source_base
#print axioms Valid.slice
#print axioms Valid.buffer
#print axioms Valid.disjoint
#print axioms Valid.work
#print axioms Valid.before
end BlobRow
end Crypto.Kzg.VerifyBlobKzgProofBatch
