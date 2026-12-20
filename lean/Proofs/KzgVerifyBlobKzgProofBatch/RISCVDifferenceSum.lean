import Proofs.KzgVerifyBlobKzgProofBatch.NativePacket
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom request instructionBound)

open Differences (Progress Sums)

variable {ctx : Context} {rom : Rom} {v : Input} {r : Region} {a : Batch} {s t u : CPU}

theorem Site.last_inputs (h : Site ctx rom .differences r v.blobs.size s)
    (ready : Ready r v.capacity v.blobs.size)
    (left : Progress v r s.mem a v.blobs.size) :
    Inputs .differences r v.blobs.size h.cpu.mem a := by
  obtain ⟨header,frame⟩ := h.prepare ready
  exact (left.keep ready (Differences.Frame.from_linear frame le_rfl)).inputs header

theorem Site.last_pair (h : Site ctx rom .differences r v.blobs.size s)
    (g : Site ctx rom .differences r v.blobs.size t)
    (ready : Ready r v.capacity v.blobs.size) (stack : s.reg 2 = t.reg 2)
    (left : Progress v r s.mem a v.blobs.size)
    (right : Progress v r t.mem a v.blobs.size) :
    ∃ trace u z, Run ctx rom .differences r v.blobs.size a s trace u ∧
      Run ctx rom .differences r v.blobs.size a t trace z :=
  h.pair g ready stack (h.last_inputs ready left) (g.last_inputs ready right)

theorem Run.last {trace : Trace} (h : Run ctx rom .differences r v.blobs.size a s trace u)
    (ready : Ready r v.capacity v.blobs.size) (before : Progress v r s.mem a v.blobs.size) :
    Sums v r u.mem a ∧ u.pc = link ctx .differences ∧
    u.reg 2 = s.reg 2 ∧ trace.steps ≤ 20 + instructionBound v.blobs.size := by
  obtain ⟨out,frame,last⟩ := h.result ready
  exact ⟨before.finish ready out frame,last⟩

#print axioms Site.last_inputs
#print axioms Site.last_pair
#print axioms Run.last
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
