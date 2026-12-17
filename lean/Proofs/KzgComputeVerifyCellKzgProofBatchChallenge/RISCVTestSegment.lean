import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVItems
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

def testEvents (pc : Address) : Trace := [[.fetch pc 4]]

theorem test_observation (j : Iteration) (s : CPU) :
    (testBlock j.phase).trace s = testEvents s.pc := by
  cases j with
  | commit => rw [phase,testBlock,Block.trace,Block.code,commitExit_bytes];rfl
  | proof => rw [phase,testBlock,Block.trace,Block.code,proofExit_bytes];rfl
  | cell => rw [phase,testBlock,Block.trace,Block.code,cellExit_bytes];rfl

theorem test_grants (j : Iteration) (s : CPU) :
    Crypto.X25519.Invert.RISCV64.DataGrants (testBlock j.phase).code s := by
  cases j with
  | commit => rw [phase,testBlock,Block.code,commitExit_bytes];exact ⟨rfl,trivial⟩
  | proof => rw [phase,testBlock,Block.code,proofExit_bytes];exact ⟨rfl,trivial⟩
  | cell => rw [phase,testBlock,Block.code,cellExit_bytes];exact ⟨rfl,trivial⟩

def atTest (j : Iteration) (base _sp : Address) (_q : Request) (_k : Nat) : Trace :=
  testEvents (base + BitVec.ofNat 64 (testBlock j.phase).offset)

theorem checked_test (ctx : IndexMark.Context base b stk fixed s) (_h : AtHead s b q j.phase k)
    (pos : Located base (testBlock j.phase) s) :
    ctx.Checked (j.atTest base (s.reg 2#5) q k) (compareCount s j.phase) := by
  have obs := test_observation j s
  have pc := pos
  unfold Located at pc
  rw [pc] at obs
  have same : compareCount s j.phase = (testBlock j.phase).eval s := by cases j <;> rfl
  rw [atTest,← obs,same]
  apply ctx.block pos (test_grants j s)
  rw [obs]
  intro e he a ha
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := List.mem_singleton.mp ha
  have len : 582 ≤ Crypto.Keccak256.byteLength riscvInstructions + 2 := by decide +kernel
  exact IndexMark.fetch (fun n hn => ctx.held n (Nat.lt_of_lt_of_le hn len))
    (testBlock j.phase).offset 4 (by cases j <;> decide +kernel)

#print axioms checked_test
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
