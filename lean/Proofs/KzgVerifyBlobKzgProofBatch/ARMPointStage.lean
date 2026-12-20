import Proofs.KzgVerifyBlobKzgProofBatch.ARMGate

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)
open Arm64 (State)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : State}


open EthLib.Cryptography.Kzg (Bytes48)

inductive Stage (r : PointRow) (p : Placement) (base : Address) (s : State) :
    List (Crypto.ARM64.Imported.InstructionObservation) → List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | call {args body t} (start : Start r p base s)
      (run : Segment r p base s args body t) : Stage r p base s args body t

theorem Stage.post {args body} (h : Stage r p base s args body u) :
    u.pc = link r base ∧
    PointResult (r.read s.mem) r.output.base u.mem (u.readReg64 .x0) ∧
    ∀ q, r.scratch.Contains q → ¬r.output.Contains q → u.mem.cells q = s.mem.cells q := by
  cases h with
  | call start run => exact ⟨run.pc,run.value start,run.writes start⟩

theorem Stage.column {args body} {b : BlobRow} {src : Region} {proof : Bool} {c : Bytes48}
    (h : Stage (b.point src proof) p base s args body u)
    (read : (b.point src proof).read s.mem = c) :
    let dest := (if proof then Column.pg else Column.cg).cell b.scratch b.count b.index
    PointResult c dest.base u.mem (u.readReg64 .x0) ∧ Limited b dest s.mem u.mem := by
  obtain ⟨_,value,frame⟩ := h.post
  rw [read,Column.point_output] at value
  rw [Column.point_output] at frame
  exact ⟨value,frame⟩

#print axioms Stage.post
#print axioms Stage.column
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
