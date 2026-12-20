import Proofs.KzgVerifyBlobKzgProofBatch.X86PointResult
import Proofs.KzgVerifyBlobKzgProofBatch.RowWrites

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open X86
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerEncoded)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : Cpu} {adx : Bool} {auth : Authority}

theorem Segment.writes {args body} (walk : Segment r p base adx auth s args body u)
    (h : Start r p base adx auth s)
    (away : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.scratch) :
    ∀ q, r.scratch.Contains q → ¬r.output.Contains q → (Crypto.X86_64.byteView u.mem).cells q = (Crypto.X86_64.byteView s.mem).cells q := by
  obtain ⟨_,entry,_,mem⟩ := h.enter
  intro q inside out
  rw [← entry.destination] at out
  have eq := walk.result.frame q (fun hit => entry.frame.away q ⟨hit,inside⟩) (.inr out)
  have first := BlsPairingCheck.outside_store (Crypto.X86_64.byteView s.mem) (link r base)
    h.frame.linkValid q (fun hit => away q ⟨hit,inside⟩)
  refine Eq.trans ?_ first
  rw [← Crypto.X86_64.byteView_write64,← mem]
  exact congrArg (fun b => some (none,b)) eq

#print axioms Segment.writes
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
