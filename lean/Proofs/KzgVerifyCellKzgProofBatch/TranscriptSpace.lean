import Proofs.KzgVerifyCellKzgProofBatch.TranscriptMemory

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open BatchImages.Workspace (slot Usable)
open CellChallenge (Entry)
open Table (Prefix Room)

def record (l : Layout) (v : Input) := slot (l.scratch v) 274472 56
def field (l : Layout) (v : Input) := slot (l.scratch v) 262144 32
def head (l : Layout) (v : Input) := regionSlice (Columns.area l v 9) 0 8

variable {l : Layout} {v : Input} {p : Prefix} {es : Array Entry} {k : Stack}

theorem record_base (l : Layout) (v : Input) :
    (record l v).base = l.work + 8 + 274472 := by
  rw [BitVec.add_assoc]
  rfl

theorem field_base (l : Layout) (v : Input) :
    (field l v).base = l.work + 8 + 262144 := by
  rw [BitVec.add_assoc]
  rfl

theorem head_base (l : Layout) (v : Input) :
    (head l v).base = (Columns.area l v 9).base := by simp [head,regionSlice]

theorem record_layout : (layout l v p es).request = record l v := by
  have eq := record_base l v
  exact congrArg (fun a => Region.mk a 56) eq.symm

theorem ready (h : Room l v k) :
    BatchImages.Workspace.Ready (l.scratch v) v.capacity v.commitments.size :=
  ⟨h.space.valid.storage,h.space.valid.workAligned,Nat.le_refl _,h.ready.space⟩

theorem usable (h : Room l v k) :
    Usable (l.scratch v) 274472 56 ∧ Usable (l.scratch v) 262144 32 := by
  have space := (ready h).space
  exact ⟨(ready h).usable _ _ (by decide) (by omega),(ready h).usable _ _ (by decide) (by omega)⟩

theorem head_valid (h : Room l v k) :
    (head l v).Valid ∧ Within (head l v) (Columns.area l v 9) := by
  have valid := (Columns.usable h.space.valid h.ready 9 (by decide)).valid
  have fits : 0 + 8 ≤ (Columns.area l v 9).bytes := by
    change 0 + 8 ≤ 112 + 2160 * v.commitments.size
    omega
  exact ⟨regionSlice_valid _ _ _ valid fits,regionSlice_inside _ _ _ valid fits⟩

theorem separate (h : Room l v k) (i : Nat) (lt : i < 11) :
    (record l v).Disjoint (Columns.area l v i) := by
  have space := (ready h).space
  have ordered : 274472 + 56 ≤ Columns.offset v.commitments.size i := by
    induction i with
    | zero => rw [Columns.offset]; decide
    | succ j ih =>
      have prev := ih (by omega)
      rw [Columns.offset]
      omega
  apply (ready h).separate ordered
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
    simp only [Columns.offset,Columns.bytes,BatchImages.Workspace.msm]
    omega
  | _+11 => omega

theorem apart (h : Room l v k) : (record l v).Disjoint (head l v) :=
  fun a hit => separate h 9 (by decide) a ⟨hit.1,(head_valid h).2 a hit.2⟩

#print axioms usable
#print axioms head_valid
#print axioms separate
#print axioms apart
end Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
