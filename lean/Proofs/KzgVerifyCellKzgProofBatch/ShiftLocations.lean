import Proofs.KzgVerifyCellKzgProofBatch.DomainFrame
import Proofs.KzgVerifyCellKzgProofBatch.TotalCopy

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Table (Room)
open Crypto.Reference.KzgCellIndices (indexValue check)
open BatchImages.IndexCheck (Stored data)

def area (l : Layout) (v : Input) := Columns.area l v 7
def cell (l : Layout) (v : Input) (i : Nat) := BatchInverse.slot (area l v) i
def indices (l : Layout) (v : Input) := data l.indices (.cell v)

variable {l : Layout} {v : Input} {k : Stack} {i j : Nat} {m n : Arm64.Memory}

theorem base (l : Layout) (v : Input) (i : Nat) :
    (area l v).base + (BitVec.ofNat 64 i <<< 5) = (cell l v i).base := by
  simp only [cell,BatchInverse.slot,Crypto.HMACSHA256.regionSlice,BitVec.ofNat_mul]
  bv_omega

theorem fits (lt : i < v.commitments.size) (l : Layout) :
    32 * i + 32 ≤ (area l v).bytes := by
  change _ ≤ 32 * v.commitments.size
  omega

theorem location (r : Room l v k) (lt : i < v.commitments.size) :
    (cell l v i).Valid ∧ Within (cell l v i) (area l v) := by
  have a := (Columns.usable r.space.valid r.ready 7 (by decide)).valid
  exact ⟨regionSlice_valid _ _ _ a (fits lt l),regionSlice_inside _ _ _ a (fits lt l)⟩

theorem separate (r : Room l v k) (a : j < i) (b : i < v.commitments.size) :
    (cell l v j).Disjoint (cell l v i) :=
  regionSlices_disjoint _ _ _ _ _ (Columns.usable r.space.valid r.ready 7 (by decide)).valid
    (by omega) (fits b l)

theorem disjoint (r : Room l v k) : (domain l).Disjoint (area l v) := by
  have h := r.space.valid.workspace r.ready.space
  apply h.separate (a := 0) (al := 262144)
  all_goals have := h.space; simp only [Columns.offset,Columns.bytes]; omega

theorem source (r : Room l v k) (bound : j < 128) :
    (slot (l.work + 8) j).Valid ∧ Within (slot (l.work + 8) j) (domain l) := by
  have fit : 64*j < 8192 := by omega
  have valid : (domain l).Valid := (usable r).valid
  exact ⟨RootsOfUnity.element_valid valid fit,fun _ => RootsOfUnity.element_contains valid fit⟩

theorem indexBound (h : Ready v) (lt : i < v.indices.length) :
    indexValue v.indices[i] < 128 := by
  have valid := h.valid
  unfold check at valid
  split at valid
  · rename_i all
    exact of_decide_eq_true (List.all_eq_true.mp all _ (List.getElem_mem lt))
  contradiction

theorem readIndex (h : Stored l.indices (.cell v) m) (lt : i < v.indices.length) :
    m.read64 (indices l v + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (indexValue v.indices[i]) := by
  have eq : (m.read64 (indices l v + BitVec.ofNat 64 (8 * i))).toNat =
      indexValue v.indices[i] := h.words ⟨i,lt⟩
  simp [← eq]

theorem held (r : Room l v k) (h : BatchInverse.Outside (area l v) m n) :
    Unchanged m n l.indices.area ∧ Unchanged m n k.localFrame := by
  have inside := (Columns.usable r.space.valid r.ready 7 (by decide)).inside
  exact ⟨fun q hit => h q (fun z => (r.space.valid.stable .indices).1 q ⟨hit,inside q z⟩),
    fun q hit => h q (fun z => r.space.scratch q ⟨Stack.local_in r.space.room q hit,inside q z⟩)⟩

#print axioms base
#print axioms location
#print axioms separate
#print axioms disjoint
#print axioms source
#print axioms indexBound
#print axioms readIndex
#print axioms held
end Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
