import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Path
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

/-- The prefix ends at the first comparison or at a real machine return. -/
inductive Front (s : Cpu) (b : Buffers) (q : Request) : Cpu → Prop
  | returned {out : Cpu} (result : EarlyResult s out b q) : Front s b q out
  | loop {v : Cpu} (pc : Located s.rip .commitBound v)
      (head : AtHead v b q .commit 0) : Front s b q v

theorem Screen.front (a : EntryData s b q fixed) (opened : BeforeWrite s (afterGuard s))
    (path : Screen b q s u) :
    ∃ xs out, Path s.rip s xs out ∧ (Walk.trace Block.trace xs).length ≤ 160 ∧ Front s b q out := by
  obtain ⟨steps,route,bound,_⟩ := path.walk
  have length (last : Block) :
      (Walk.trace Block.trace (steps ++ [(last,u)])).length ≤ 160 := by
    apply Nat.le_trans (Walk.bounded Block.trace Block.trace_bound _)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  rcases path.outcome a opened with ⟨site,_,pc,result⟩ | ⟨v,pc,inputs,kept⟩
  · have leave : Path s.rip u [(.leave site,u)] (execute site.code u) :=
      Walk.one (b := Block.leave site) pc
    exact ⟨_,_,route.append leave,length _,.returned result⟩
  · obtain ⟨placed,head⟩ := inputs.start v (kept.locals_ready a)
    have prepare : Path s.rip u [(.request,u)] (installed u) :=
      Walk.one (b := Block.request) pc
    have pos := placed.pc
    rw [pc,BitVec.add_assoc] at pos
    exact ⟨_,_,route.append prepare,length _,.loop pos head⟩

theorem EntryData.front (a : EntryData s b q fixed)
    (small : canonical (s.rip + 505#64) = true)
    (mismatch : canonical (s.rip + 525#64) = true) :
    ∃ xs out, Path s.rip s xs out ∧ (Walk.trace Block.trace xs).length ≤ 160 ∧ Front s b q out := by
  obtain ⟨opened,u,result⟩ := a.screened small mismatch
  apply result.front a opened

#print axioms EntryData.front
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
