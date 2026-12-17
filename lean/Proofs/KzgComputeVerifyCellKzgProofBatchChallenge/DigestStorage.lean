import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Transcript.Loaded

open Crypto.Baseline (Address Region)

theorem storage {b : Buffers} {q : Request} {es : Array CellChallenge.Entry} {mem : Arm64.Memory}
    {req work out p : Address} {frame : Region} (h : Loaded b q es mem req work out)
    (used : ∃ r ∈ CellChallenge.exclusive ⟨q.commitments,es⟩ out (work + 8#64) frame, r.Contains p) :
    b.scratch.Contains p ∨ frame.Contains p := by
  obtain ⟨r,member,hit⟩ := used
  have equal : CellChallenge.exclusive ⟨q.commitments,es⟩ out (work + 8#64) frame =
      [b.field,b.inner q.m q.n,frame] := by
    rw [h.resultPtr,h.scratchPtr]
    simp only [CellChallenge.exclusive,CellChallenge.Inputs.work,CellChallenge.workspace,
      h.size,← Buffers.inner_base]
    rfl
  rw [equal] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact .inl ((h.ready.inside _ (by simp)).2 p hit)
  · exact .inl ((h.ready.slices (r := b.inner q.m q.n)
      (List.mem_append_right _ (by simp [Buffers.localWrites]))).2.2 p hit)
  · exact .inr hit

#print axioms storage
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Transcript.Loaded
