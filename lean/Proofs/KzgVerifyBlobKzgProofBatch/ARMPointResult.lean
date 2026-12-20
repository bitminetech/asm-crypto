import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointPair
import Proofs.KzgVerifyBlobKzgProofBatch.PointResult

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

theorem Start.bytes (h : Start r p base s) :
    inputBytes (launch r.proof p base s) = r.read s.mem := by
  obtain ⟨_,entry,_,mem⟩ := h.enter
  unfold inputBytes PointRow.read
  rw [mem,entry.source]

theorem Segment.value {args body} (walk : Segment r p base s args body u) (h : Start r p base s) :
    PointResult (r.read s.mem) r.output.base u.mem (u.readReg64 .x0) := by
  have entry := h.enter.2.1
  rw [← h.bytes]
  refine ⟨walk.result.status,?_⟩
  rw [← entry.out]
  exact walk.result.point

theorem Segment.rejected {args body} {v : Input} {a : Batch}
    (walk : Segment r p base s args body u) (h : Start r p base s)
    (bad : Failed v r.index a r.check) (data : r.read s.mem = PointRow.encoded bad) :
    u.pc = base + BitVec.ofNat 64 (armFailure r.check).pc ∧
    u.readReg64 .x0 = r.check.raw ∧ reference v = (r.check.code,none) := by
  have value := walk.value h
  rw [data] at value
  refine ⟨walk.pc.trans ?_,PointRow.failure bad value⟩
  cases eq : r.proof <;> simp [link,PointRow.check,eq,armFailure]

#print axioms Start.bytes
#print axioms Segment.value
#print axioms Segment.rejected
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
