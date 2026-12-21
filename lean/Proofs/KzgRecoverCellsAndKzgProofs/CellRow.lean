import Proofs.KzgRecoverCellsAndKzgProofs.Arena
import Proofs.KzgRecoverCellsAndKzgProofs.Outcome

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Kzg.BatchImages.Workspace (Usable slot)

structure CellRow where
  input : Region
  scratch : Region
  capacity : Nat
  count : Nat
  index : Nat

namespace CellRow

def source (r : CellRow) := regionSlice r.input (2048*r.index) 2048
def offset (_r : CellRow) := 0
def array (r : CellRow) := slot r.scratch r.offset 262144
def poly (r : CellRow) := slot r.scratch (r.offset + 2048*r.index) 2048

structure Valid (r : CellRow) : Prop where
  ready : BatchImages.Workspace.Ready r.scratch r.capacity 0
  limit : r.count ≤ 128
  range : r.index < r.count
  size : 2048*r.count ≤ r.input.bytes
  inputValid : r.input.Valid
  separate : r.input.Disjoint r.scratch

variable {r : CellRow}

theorem source_base (r : CellRow) :
    r.input.base + (BitVec.ofNat 64 r.index <<< 11) = r.source.base := by
  change _ = r.input.base + BitVec.ofNat 64 (2048*r.index)
  rw [BitVec.ofNat_mul]
  bv_omega

theorem Valid.slice (h : r.Valid) :
    r.source.Valid ∧ ∀ p, r.source.Contains p → r.input.Contains p := by
  have fits : 2048*r.index + 2048 ≤ r.input.bytes := by have := h.range; have := h.size; omega
  exact ⟨regionSlice_valid _ _ _ h.inputValid fits, regionSlice_inside _ _ _ h.inputValid fits⟩

theorem Valid.buffer (h : r.Valid) : Usable r.scratch (r.offset + 2048*r.index) 2048 := by
  have := h.ready.space
  have lim := h.limit
  have := h.range
  unfold offset
  exact h.ready.usable _ _ (by omega) (by omega)

theorem Valid.disjoint (h : r.Valid) : r.poly.Disjoint r.source :=
  fun x hit => h.separate x ⟨h.slice.2 x hit.2,h.buffer.inside x hit.1⟩

theorem output_base (r : CellRow) :
    r.array.base + (BitVec.ofNat 64 r.index <<< 11) = r.poly.base := by
  simp only [array,poly,slot,regionSlice,BitVec.ofNat_add,BitVec.ofNat_mul]
  bv_omega

def make (l : Layout) (v : Input) (k : Nat) : CellRow :=
  ⟨l.cells.payload 2048 v.cells.size,l.scratch v,v.capacity,v.cells.size,k⟩

theorem make_valid {l : Layout} {v : Input} (layout : l.Valid v) (ok : Ready v)
    {k : Nat} (row : k < v.cells.size) : (make l v k).Valid := by
  exact ⟨layout.workspace ok.space,ok.lengths.trans_le ok.hi,row,Nat.le_refl _,
    layout.cells.payload,layout.cells.separate (layout.fixed .cells).1⟩

theorem make_array (l : Layout) (v : Input) (k : Nat) :
    (make l v k).array = Arena.area l v .evaluations := rfl

theorem input_bytes {l : Layout} {v : Input} {m : Arm64.Memory}
    (h : l.Contents v m) {k : Nat} (lt : k < v.cells.size) :
    Crypto.ChaCha20.readBytes m (make l v k).source.base 2048 =
    v.cells[k] :=
  h.data.rows k lt

theorem Valid.earlier (h : r.Valid) {j : Nat} (lt : j < r.index) :
    ({r with index := j} : CellRow).poly.Disjoint r.poly := by
  have lim := h.limit
  have := h.range
  have := h.ready.space
  unfold poly offset
  apply h.ready.separate <;> dsimp only <;> omega

#print axioms make_valid
#print axioms make_array
#print axioms source_base
#print axioms output_base
#print axioms input_bytes
#print axioms Valid.disjoint
#print axioms Valid.earlier
end CellRow
end Crypto.Kzg.RecoverCellsAndKzgProofs
