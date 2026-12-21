import Proofs.KzgVerifyCellKzgProofBatch.X86PointResult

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

theorem Segment.writes {args body} (walk : Segment r c s args body u)
    (h : Start r c s)
    (away : (⟨s.regs.get .rsp - 8#64,8⟩ : Region).Disjoint r.scratch) :
    ∀ q, r.scratch.Contains q → ¬r.output.Contains q → (Crypto.X86_64.byteView u.mem).cells q = (Crypto.X86_64.byteView s.mem).cells q := by
  obtain ⟨entry,_,mem⟩ := h.enter
  intro q inside out
  rw [← entry.destination] at out
  have eq := walk.result.frame q (fun hit => entry.frame.away q ⟨hit,inside⟩) (.inr out)
  have first := BlsPairingCheck.outside_store (Crypto.X86_64.byteView s.mem) (link r c.base)
    h.frame.linkValid q (fun hit => away q ⟨hit,inside⟩)
  refine Eq.trans ?_ first
  rw [← Crypto.X86_64.byteView_write64,← mem]
  exact congrArg (fun b => some (none,b)) eq

#print axioms Segment.writes
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
