import Proofs.KzgVerifyCellKzgProofBatch.ARMPointResult

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)
open Arm64 (State)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes)

open Entrance.Blocks (Context Path)
open Entrance.Rows
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {c : Context} {s u : State}

theorem Segment.writes {args body} (walk : Segment r c s args body u)
    (h : Start r c s) :
    ∀ q, r.scratch.Contains q → ¬r.output.Contains q → u.mem.cells q = s.mem.cells q := by
  obtain ⟨entry,_,mem⟩ := h.enter
  intro q inside out
  rw [← entry.destination] at out
  have eq := walk.result.frame q (fun hit => entry.frame.away q ⟨hit,inside⟩) (.inr out)
  rwa [mem] at eq

#print axioms Segment.writes
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
