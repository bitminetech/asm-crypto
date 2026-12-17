import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Early
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86StartTable
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region)

variable {s u : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop}

theorem EntryData.screened (a : EntryData s b q fixed)
    (small : canonical (s.rip + 505#64) = true)
    (mismatch : canonical (s.rip + 525#64) = true) :
    BeforeWrite s (afterGuard s) ∧ ∃ u, Screen b q s u := by
  obtain ⟨c,k,p,pc⟩ := entry_decision a.arguments a.regions.toValid a.live small
  refine ⟨a.opened c k,?_⟩
  exact screen a.regions.toValid p pc mismatch

theorem BeforeWrite.locals_ready (h : BeforeWrite s u) (a : EntryData s b q fixed) :
    LocalFrame u b := by
  have eq : locals u = locals (saved s) := by
    unfold locals saved
    rw [h.stack,framed_stack]
  constructor <;> rw [eq]
  · exact a.local_frame.valid
  · exact a.local_frame.apart
  · exact a.local_frame.inputs

#print axioms EntryData.screened
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
