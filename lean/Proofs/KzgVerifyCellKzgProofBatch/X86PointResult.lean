import Proofs.KzgVerifyCellKzgProofBatch.X86PointPair
import Proofs.KzgVerifyCellKzgProofBatch.PointResult

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open X86
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerEncoded)

open Entrance.Blocks (Context)
open Entrance.Rows
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {c : Context} {s u : Cpu}

theorem Start.bytes (h : Start r c s) (v : r.Valid)
    (away : (⟨s.regs.get .rsp - 8#64,8⟩ : Region).Disjoint r.input) :
    callerEncoded (launch r c s) = r.read (Crypto.X86_64.byteView s.mem) := by
  obtain ⟨entry,_,mem⟩ := h.enter
  unfold callerEncoded PointRow.read
  rw [entry.inp,mem,Crypto.X86_64.byteView_write64,← read_word_bytes]
  have eq := words_of_same_cells r.source v.source_info.1 (by exact Nat.le_refl 48)
    (fun a hit => BlsPairingCheck.outside_store (Crypto.X86_64.byteView s.mem) (link r c.base)
      h.frame.linkValid a (fun bad => away a ⟨bad,v.source_info.2.2 a hit⟩))
  rw [eq]

theorem Segment.value {args body} (walk : Segment r c s args body u) (h : Start r c s) (v : r.Valid)
    (away : (⟨s.regs.get .rsp - 8#64,8⟩ : Region).Disjoint r.input) :
    PointResult (r.read (Crypto.X86_64.byteView s.mem)) r.output.base (Crypto.X86_64.byteView u.mem) (u.regs.get .rax) := by
  have entry := h.enter.1
  rw [← h.bytes v away]
  refine ⟨walk.result.status,?_⟩
  rw [← entry.out]
  exact walk.result.success

#print axioms Start.bytes
#print axioms Segment.value
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
