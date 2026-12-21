import Proofs.KzgVerifyCellKzgProofBatch.InterpolationCopy
import Proofs.KzgVerifyCellKzgProofBatch.LinearInterpolant

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Scaling
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Table (Room)
open Crypto.Reference.KzgCellIndices (indexValue check)
open BatchImages.IndexCheck (Stored data)

def area (l : Layout) (v : Input) := Columns.area l v 8
def cell (l : Layout) (v : Input) (i : Nat) := BatchInverse.slot (area l v) i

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
  have a := (Columns.usable r.space.valid r.ready 8 (by decide)).valid
  exact ⟨regionSlice_valid _ _ _ a (fits lt l),regionSlice_inside _ _ _ a (fits lt l)⟩

theorem separate (r : Room l v k) (a : j < i) (b : i < v.commitments.size) :
    (cell l v j).Disjoint (cell l v i) :=
  regionSlices_disjoint _ _ _ _ _ (Columns.usable r.space.valid r.ready 8 (by decide)).valid
    (by omega) (fits b l)

def exponent (l : Layout) (v : Input) := BatchImages.Workspace.slot (l.scratch v) 262208 32

theorem exponent_base (l : Layout) (v : Input) :
    (exponent l v).base = (Accumulator.temporary l v).base + 32#64 := by
  change (l.scratch v).base + 262216#64 = (l.scratch v).base + 262184#64 + 32#64
  rw [BitVec.add_assoc];rfl

theorem exponent_info (r : Room l v k) :
    BatchImages.Workspace.Usable (l.scratch v) 262208 32 ∧
    (exponent l v).Disjoint (Accumulator.temporary l v) := by
  have w := r.space.valid.workspace r.ready.space
  have := w.space
  exact ⟨w.usable _ _ (by decide) (by omega),fun q hit =>
    w.separate (a := 262176) (al := 32) (b := 262208) (bl := 32) (by decide) (by omega) q ⟨hit.2,hit.1⟩⟩

theorem exponent_column (r : Room l v k) (a : Nat) (lt : a < 10) :
    (exponent l v).Disjoint (Columns.area l v a) := by
  have w := r.space.valid.workspace r.ready.space
  apply w.separate
  all_goals
    have := w.space
    match a with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [Columns.offset,Columns.bytes]
      omega
    | _+10 => omega

theorem exponent_point (r : Room l v k) (b : Linear) :
    (exponent l v).Disjoint (b.output l v) := by
  have w := r.space.valid.workspace r.ready.space
  apply w.separate
  all_goals have := w.space; cases b <;> simp [Linear.result] <;> omega

#print axioms base
#print axioms fits
#print axioms location
#print axioms separate
#print axioms exponent_base
#print axioms exponent_info
#print axioms exponent_column
#print axioms exponent_point
end Crypto.Kzg.VerifyCellKzgProofBatch.Scaling
