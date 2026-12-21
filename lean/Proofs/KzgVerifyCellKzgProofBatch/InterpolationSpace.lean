import Proofs.KzgVerifyCellKzgProofBatch.LinearColumns
import Proofs.KzgVerifyCellKzgProofBatch.TotalClear

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
open Crypto.Baseline (Address Region)
open BatchImages.Workspace (slot Usable msm)
open Crypto.BlsMillerLoop (Stack)
open EthLib.Cryptography.Bls (Fr)

def area (l : Layout) (v : Input) := slot (l.scratch v) 262240 2048

def cell (l : Layout) (v : Input) (i : Nat) := BatchInverse.slot (area l v) i

variable {v : Input} {l : Layout} {f : Stack} {i : Nat} {m t : Arm64.Memory}

theorem base (l : Layout) (v : Input) :
    (area l v).base = l.work + 8#64 + 262240#64 := by
  rw [BitVec.add_assoc]
  rfl

theorem usable (r : Table.Room l v f) : Usable (l.scratch v) 262240 2048 := by
  have h := r.space.valid.workspace r.ready.space
  exact h.usable _ _ (by decide) (by have := h.space; omega)

theorem column (r : Table.Room l v f) (lt : i < 11) :
    (area l v).Disjoint (Columns.area l v i) := by
  have h := r.space.valid.workspace r.ready.space
  have sp := h.space
  apply h.separate
  all_goals
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [Columns.offset,Columns.bytes,msm]
      omega
    | _+11 => omega

theorem point (r : Table.Room l v f) (k : Linear) :
    (area l v).Disjoint (Linear.output k l v) := by
  have h := r.space.valid.workspace r.ready.space
  have sp := h.space
  apply h.separate <;> cases k <;> simp [Linear.result] <;> omega

theorem outside (r : Table.Room l v f) (h : Totals.Clear (area l v).base 2048 m t) :
    BatchInverse.Outside (area l v) m t :=
  fun q miss => h.frame q (Crypto.ARM64.Imported.caller_outside_delta _ (usable r).valid q miss)

open Crypto.BlsMillerLoop (Within)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)

theorem fits (l : Layout) (v : Input) (lt : i < 64) :
    32 * i + 32 ≤ (area l v).bytes := by
  change 32 * i + 32 ≤ 2048
  omega

theorem location (r : Table.Room l v f) (lt : i < 64) :
    (cell l v i).Valid ∧ Within (cell l v i) (area l v) := by
  have a := (usable r).valid
  exact ⟨regionSlice_valid _ _ _ a (fits l v lt),regionSlice_inside _ _ _ a (fits l v lt)⟩

theorem separate (r : Table.Room l v f) {j : Nat} (a : j < i) (b : i < 64) :
    (cell l v j).Disjoint (cell l v i) :=
  regionSlices_disjoint _ _ _ _ _ (usable r).valid (by omega) (fits l v b)

theorem zero (h : Totals.Zero t (area l v).base 2048) (lt : i < 64) :
    BatchInverse.residue t (cell l v i).base = FrInverse.encodeValue (0 : Fr) := by
  exact h.scalar (i := 32 * i) (by omega)

#print axioms base
#print axioms usable
#print axioms column
#print axioms point
#print axioms outside
#print axioms fits
#print axioms location
#print axioms separate
#print axioms zero
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
