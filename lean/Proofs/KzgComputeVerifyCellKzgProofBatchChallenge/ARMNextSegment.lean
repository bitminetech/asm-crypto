import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMItems
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : State} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
variable {stk : Region} {k : Nat}

def nextEvents (j : Iteration) (pc sp : Address) : Trace :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+backBytes j.phase,sp,sp,[]⟩]

theorem next_observation (j : Iteration) (s : State) :
    (nextBlock j.phase).trace s = j.nextEvents s.pc s.sp := by
  cases j with
  | commit =>
    have endpc : (runDecoded (commitNext ++ commitBack) s).pc =
        s.pc + backBytes .commit := by rw [commit_advance];rfl
    rw [phase,nextBlock,Block.trace,Block.code,nextEvents,phase,← endpc,commitNext_bytes,commitBack_bytes]
    rfl
  | proof =>
    have endpc : (runDecoded (proofNext ++ proofBack) s).pc =
        s.pc + backBytes .proof := by rw [proof_advance];rfl
    rw [phase,nextBlock,Block.trace,Block.code,nextEvents,phase,← endpc,proofNext_bytes,proofBack_bytes]
    rfl
  | cell =>
    have endpc : (runDecoded (cellNext ++ cellBack) s).pc =
        s.pc + backBytes .cell := by rw [cell_advance];rfl
    rw [phase,nextBlock,Block.trace,Block.code,nextEvents,phase,← endpc,cellNext_bytes,cellBack_bytes]
    rfl

def atNext (j : Iteration) (base sp : Address) : Trace :=
  j.nextEvents (base + BitVec.ofNat 64 (nextBlock j.phase).offset) sp

theorem checked_next (j : Iteration) (ctx : IndexMark.Context base b stk fixed u)
    (sameCPU : Unchanged u s)
    (pos : Located base (nextBlock j.phase) s)
    : ReplayAt base s (j.atNext base (s.sp)) (advanceLoop s j.phase) ∧
      Allowed (ownership b stk fixed) (j.atNext base (s.sp)) := by
  have obs := next_observation j s
  have pc := pos
  unfold Located at pc
  rw [pc] at obs
  have same : advanceLoop s j.phase = (nextBlock j.phase).eval s := by cases j <;> rfl
  rw [atNext,← obs,same]
  have live := sameCPU.status.trans ctx.live
  refine ⟨(nextBlock j.phase).replay pos (by rw [sameCPU.memory];exact ctx.code) ?_,?_⟩
  · rw [← same]
    cases j <;> simp only [phase,advanceLoop,commit_advance,proof_advance,cell_advance] <;> exact live
  rw [obs,nextEvents]
  intro e hit
  rcases List.mem_cons.mp hit with rfl|other
  · exact IndexMark.straight ctx.held _ (by cases j <;> decide +kernel) _ _
  obtain rfl := List.mem_singleton.mp other
  rw [BitVec.add_assoc,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
  exact IndexMark.straight ctx.held _ (by cases j <;> decide +kernel) _ _

#print axioms checked_next
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
