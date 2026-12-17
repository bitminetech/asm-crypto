import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region)

variable {s u : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop}

/-- The prefix ends at the first comparison or at a real machine return. -/
inductive Front (s : CPU) (b : Buffers) (q : Request) : CPU → Prop
  | returned {out : CPU} (result : EarlyResult s out b q) : Front s b q out
  | loop {v : CPU} (pc : Located s.pc .commitBound v)
      (head : AtHead v b q .commit 0) : Front s b q v

theorem Screen.front (a : EntryData s b q fixed) (opened : BeforeWrite s (afterGuard s))
    (path : Screen b q s u) :
    ∃ xs out, Path s.pc s xs out ∧ (Walk.trace Block.trace xs).length ≤ 160 ∧ Front s b q out := by
  obtain ⟨steps,route,bound,_⟩ := path.walk
  have length (last : Block) :
      (Walk.trace Block.trace (steps ++ [(last,u)])).length ≤ 160 := by
    apply Nat.le_trans (Walk.bounded Block.trace Block.trace_bound _)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  rcases path.outcome a opened with ⟨site,_,pc,result⟩ | ⟨v,pc,inputs,kept⟩
  · have leave : Path s.pc u [(.leave site,u)] (run site.code u) :=
      Walk.one (b := Block.leave site) pc
    exact ⟨_,_,route.append leave,length _,.returned result⟩
  · obtain ⟨placed,head⟩ := inputs.start v
    have prepare : Path s.pc u [(.request,u)] (installed u) :=
      Walk.one (b := Block.request) pc
    have pos := placed.pc
    rw [pc,BitVec.add_assoc] at pos
    exact ⟨_,_,route.append prepare,length _,.loop pos head⟩

theorem EntryData.front (a : EntryData s b q fixed) :
    ∃ xs out, Path s.pc s xs out ∧ (Walk.trace Block.trace xs).length ≤ 160 ∧ Front s b q out := by
  obtain ⟨opened,u,result⟩ := a.screened
  apply result.front a opened

#print axioms EntryData.front
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
