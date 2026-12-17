import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVItems
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.RISCV64.SailPort

namespace Iteration
variable {s t v u w z : CPU} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
variable {stk : Region} {k : Nat}

def nextEvents (pc : Address) : Trace := [[.fetch pc 2],[.fetch (pc+2#64) 2]]

theorem next_observation (j : Iteration) (s : CPU) :
    (nextBlock j.phase).trace s = nextEvents s.pc := by
  cases j with
  | commit =>
    rw [phase,nextBlock,Block.trace,Block.code,commitNext_bytes,commitBack_bytes]
    rfl
  | proof =>
    rw [phase,nextBlock,Block.trace,Block.code,proofNext_bytes,proofBack_bytes]
    rfl
  | cell =>
    rw [phase,nextBlock,Block.trace,Block.code,cellNext_bytes,cellBack_bytes]
    rfl

def atNext (j : Iteration) (base _sp : Address) : Trace :=
  nextEvents (base + BitVec.ofNat 64 (nextBlock j.phase).offset)

theorem checked_next (j : Iteration) (ctx : IndexMark.Context base b stk fixed u)
    (sameCPU : Unchanged u s)
    (pos : Located base (nextBlock j.phase) s)
    : ReplayAt base s (j.atNext base (s.reg 2#5)) (advanceLoop s j.phase) ∧
      Allowed (ownership b stk fixed) (j.atNext base (s.reg 2#5)) := by
  have obs := next_observation j s
  have pc := pos
  unfold Located at pc
  rw [pc] at obs
  have same : advanceLoop s j.phase = (nextBlock j.phase).eval s := by cases j <;> rfl
  rw [atNext,← obs,same]
  refine ⟨(nextBlock j.phase).replay pos (by rw [sameCPU.memory];exact ctx.code)
    ⟨ctx.exec.align,by rw [sameCPU.memory];exact ctx.exec.executable⟩ ?_,?_⟩
  · cases j with
    | commit =>
      rw [phase,nextBlock,Block.code,commitNext_bytes,commitBack_bytes]
      exact ⟨rfl,rfl,trivial⟩
    | proof =>
      rw [phase,nextBlock,Block.code,proofNext_bytes,proofBack_bytes]
      exact ⟨rfl,rfl,trivial⟩
    | cell =>
      rw [phase,nextBlock,Block.code,cellNext_bytes,cellBack_bytes]
      exact ⟨rfl,rfl,trivial⟩
  rw [obs,nextEvents]
  have len : 582 ≤ Crypto.Keccak256.byteLength riscvInstructions + 2 := by decide +kernel
  have held := fun (i : Nat) (lt : i < 582) => ctx.held i (Nat.lt_of_lt_of_le lt len)
  intro e seen a hit
  rcases List.mem_cons.mp seen with rfl|other
  · obtain rfl := List.mem_singleton.mp hit
    exact IndexMark.fetch held _ 2 (by cases j <;> decide +kernel)
  obtain rfl := List.mem_singleton.mp other
  obtain rfl := List.mem_singleton.mp hit
  rw [BitVec.add_assoc,show 2#64 = BitVec.ofNat 64 2 from rfl,← BitVec.ofNat_add]
  exact IndexMark.fetch held _ 2 (by cases j <;> decide +kernel)

#print axioms checked_next
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
