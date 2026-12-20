import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointPair
import Proofs.KzgVerifyBlobKzgProofBatch.PointResult

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : CPU}

theorem Start.bytes (h : Start r p base s) :
    callerBytes (launch r.proof p base s) = r.read s.mem := by
  obtain ⟨_,entry,_,mem⟩ := h.enter
  unfold callerBytes PointRow.read
  rw [read_word_bytes,entry.inp,mem]

theorem Segment.value {env m args body f} (walk : Segment r p base s env m args body f u) (h : Start r p base s) :
    PointResult (r.read s.mem) r.output.base u.mem (u.reg 10#5) := by
  have entry := h.enter.2.1
  rw [← h.bytes]
  refine ⟨walk.callRun.value.status,?_⟩
  rw [← entry.out]
  exact walk.callRun.value.point

theorem Segment.rejected {env m args body f} {v : Input} {a : Batch}
    (walk : Segment r p base s env m args body f u) (h : Start r p base s)
    (bad : Failed v r.index a r.check) (data : r.read s.mem = PointRow.encoded bad) :
    u.pc = base + BitVec.ofNat 64 (rvFailure r.check).pc ∧
    u.reg 10#5 = r.check.raw ∧ reference v = (r.check.code,none) := by
  have value := walk.value h
  rw [data] at value
  refine ⟨walk.pc.trans ?_,PointRow.failure bad value⟩
  cases eq : r.proof <;> simp [link,PointRow.check,eq,rvFailure]

#print axioms Start.bytes
#print axioms Segment.value
#print axioms Segment.rejected
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
