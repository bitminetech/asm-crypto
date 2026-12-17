import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData
import Proofs.KzgComputeChallenge.RISCVHashAdmission

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Transcript.Loaded

open Crypto.Baseline (Address BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read8 restricted_read64)
open Crypto.Kzg.CellChallenge (Entry)

variable {b : Buffers} {q : Request} {es : Array Entry} {m : Arm64.Memory}
  {req work result : Address}

theorem restrict (h : Loaded b q es m req work result) (sc : BorrowScope) :
    Loaded b q es (restrictMem sc m) req work result := by
  refine ⟨h.toTranscript,h.requestPtr,h.scratchPtr,h.resultPtr,?_,?_,?_⟩
  · exact ⟨fun i j => (restricted_read8 _ _ _).trans (h.raw.commitment i j),
      fun i => (restricted_read64 _ _ _).trans (h.raw.commitmentIndex i),
      fun i => (restricted_read64 _ _ _).trans (h.raw.cellIndex i),
      fun i j => (restricted_read8 _ _ _).trans (h.raw.cell i j),
      fun i j => (restricted_read8 _ _ _).trans (h.raw.proof i j)⟩
  · exact ⟨fun i => (restricted_read64 _ _ _).trans (h.prepared.header i),
      fun i => (restricted_read64 _ _ _).trans (h.prepared.pointers i)⟩
  · rw [restricted_read64,h.count]

#print axioms restrict
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Transcript.Loaded
