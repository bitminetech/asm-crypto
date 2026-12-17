import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Transcript.Loaded

open Crypto.Baseline (Region Address)
open Crypto.Kzg.CellChallenge (Entry scope shared exclusive Geometry RequestLayout)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {b : Buffers} {q : Request} {es : Array Entry} {m : Arm64.Memory}
    {req work out : Address} {frame : Region} {code : List Region}
    (h : Loaded b q es m req work out)

include h
theorem header_shared (head : (⟨work,8⟩ : Region) ∈ code)
    (p : Address) (addr : p ∈ [req,req + 16#64,work]) (j : Nat) (lt : j < 8) :
    (scope (args := ⟨q.commitments,es⟩) (b.layout q.m es.size) code out
      (work + 8#64) frame).shared (p + BitVec.ofNat 64 j) := by
  have requestMem : b.request ∈ shared (args := ⟨q.commitments,es⟩) (b.layout q.m es.size) code :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have v := (h.ready.inside b.request (by simp)).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
  rcases addr with a|a|a <;> subst p
  · rw [h.requestPtr]
    exact ⟨_,requestMem,caller_region_contains_offset _ v j (by change j < 56;omega)⟩
  · rw [h.requestPtr,BitVec.add_assoc,show 16#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (16+j) by rw [BitVec.ofNat_add]]
    exact ⟨_,requestMem,caller_region_contains_offset _ v (16+j) (by change 16+j < 56;omega)⟩
  · have valid : (⟨work,8⟩ : Region).Valid := by
      rw [h.scratchPtr]
      exact (h.ready.slices (r := b.workHead q.m)
        (List.mem_append_left _ (by simp [Buffers.localReads]))).1
    exact ⟨_,List.mem_append_right _ head,caller_region_contains_offset _ valid _ lt⟩

omit h in
theorem frame_owned (p : Address) (hit : frame.Contains p) :
    (scope (args := ⟨q.commitments,es⟩) (b.layout q.m es.size) code out
      (work + 8#64) frame).exclusive p :=
  ⟨frame,by simp [exclusive],hit⟩

#print axioms header_shared
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Transcript.Loaded
