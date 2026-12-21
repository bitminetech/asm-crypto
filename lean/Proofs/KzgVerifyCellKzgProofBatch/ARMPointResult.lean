import Proofs.KzgVerifyCellKzgProofBatch.ARMPointPair
import Proofs.KzgVerifyCellKzgProofBatch.PointResult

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

theorem Start.bytes (h : Start r c s) :
    inputBytes (launch r c s) = r.read s.mem := by
  obtain ⟨entry,_,mem⟩ := h.enter
  unfold inputBytes PointRow.read
  rw [mem,entry.source]

theorem Segment.value {args body} (walk : Segment r c s args body u) (h : Start r c s) :
    PointResult (r.read s.mem) r.output.base u.mem (u.readReg64 .x0) := by
  have entry := h.enter.1
  rw [← h.bytes]
  refine ⟨walk.result.status,?_⟩
  rw [← entry.out]
  exact walk.result.point

#print axioms Start.bytes
#print axioms Segment.value
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
