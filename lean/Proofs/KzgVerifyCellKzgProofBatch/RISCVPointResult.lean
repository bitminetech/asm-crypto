import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointPair
import Proofs.KzgVerifyCellKzgProofBatch.PointResult

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

open Entrance.Blocks (Context Path)
open Entrance.Rows
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {c : Context} {s u : CPU}

theorem Start.bytes (h : Start r c s) :
    callerBytes (launch r c s) = r.read s.mem := by
  obtain ⟨entry,_,mem⟩ := h.enter
  unfold callerBytes PointRow.read
  rw [read_word_bytes,entry.inp,mem]

theorem Segment.value {env m args body f} (walk : Segment r c s env m args body f u) (h : Start r c s) :
    PointResult (r.read s.mem) r.output.base u.mem (u.reg 10#5) := by
  have entry := h.enter.1
  rw [← h.bytes]
  refine ⟨walk.callRun.value.status,?_⟩
  rw [← entry.out]
  exact walk.callRun.value.point

#print axioms Start.bytes
#print axioms Segment.value
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
