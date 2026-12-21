import Proofs.KzgVerifyCellKzgProofBatch.LinearStack

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear
open Crypto.Baseline (Address Region)
open BatchImages.Workspace (slot cellMsm cellData Usable)
open Crypto.BlsMillerLoop (Stack)

def output (k : Linear) (l : Layout) (v : Input) := slot (l.scratch v) k.result 144

variable {v : Input} {l : Layout} {f : Stack} {i : Nat}

theorem output_info (k : Linear) (r : Table.Room l v f) :
    Usable (l.scratch v) k.result 144 := by
  have h := r.space.valid.workspace r.ready.space
  have sp := h.space
  apply h.usable <;> cases k <;> simp [result] <;> omega

theorem prior (k : Linear) (r : Table.Room l v f) (lt : i < 10) :
    (Columns.area l v i).Disjoint (pool l v) ∧
    (Columns.area l v i).Disjoint (output k l v) := by
  have h := r.space.valid.workspace r.ready.space
  have sp := h.space
  have ordering :
      278528 ≤ Columns.offset v.commitments.size i ∧
      Columns.offset v.commitments.size i + Columns.bytes v.commitments.size i ≤
        cellMsm v.commitments.size := by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [Columns.offset,Columns.bytes,cellMsm,cellData]
      omega
    | _+10 => omega
  have fit : 8 + cellMsm v.commitments.size + (39208 + 32*v.commitments.size) ≤
      (l.scratch v).bytes := by unfold cellMsm cellData; omega
  have before : k.result + 144 ≤ Columns.offset v.commitments.size i := by
    cases k <;> simp [result] <;> omega
  exact ⟨h.separate ordering.2 fit,fun q hit =>
    h.separate before (bl := Columns.bytes v.commitments.size i) (by omega) q ⟨hit.2,hit.1⟩⟩

#print axioms output_info
#print axioms prior
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear
