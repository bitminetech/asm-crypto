import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMItems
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
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {stk : Region} {k : Nat}

def testEvents (j : Iteration) (pc sp : Address) (q : Request) (k : Nat) : Trace :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,
    pc+(if k < j.phase.count q then passBytes j.phase else exitBytes j.phase),sp,sp,[]⟩]

theorem test_observation (h : AtHead s b q j.phase k) :
    (testBlock j.phase).trace s = j.testEvents s.pc s.sp q k := by
  have dest := h.compare.pc
  rw [testEvents,← dest]
  cases j with
  | commit =>
    rw [phase,testBlock,Block.trace,Block.code,compareCount,commitTest_bytes,commitExit_bytes]
    simp (config := {decide := true}) [commitTestOps,commitExitOps,decodedEvents,
      instructionObservation,runDecoded,dataAccesses,execInstWithSvc,execAddSubShift,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
      State.setPC,State.advancePC,RegFile.read,State.setPState,BitVec.add_assoc]
    split <;> rfl
  | proof =>
    rw [phase,testBlock,Block.trace,Block.code,compareCount,proofTest_bytes,proofExit_bytes]
    simp (config := {decide := true}) [proofTestOps,proofExitOps,decodedEvents,
      instructionObservation,runDecoded,dataAccesses,execInstWithSvc,execAddSubShift,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
      State.setPC,State.advancePC,RegFile.read,State.setPState,BitVec.add_assoc]
    split <;> rfl
  | cell =>
    rw [phase,testBlock,Block.trace,Block.code,compareCount,cellTest_bytes,cellExit_bytes]
    simp (config := {decide := true}) [cellTestOps,cellExitOps,decodedEvents,
      instructionObservation,runDecoded,dataAccesses,execInstWithSvc,execAddSubShift,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
      State.setPC,State.advancePC,RegFile.read,State.setPState,BitVec.add_assoc]
    split <;> rfl

def atTest (j : Iteration) (base sp : Address) (q : Request) (k : Nat) : Trace :=
  j.testEvents (base + BitVec.ofNat 64 (testBlock j.phase).offset) sp q k

theorem checked_test (ctx : IndexMark.Context base b stk fixed s) (h : AtHead s b q j.phase k)
    (pos : Located base (testBlock j.phase) s) :
    ctx.Checked (j.atTest base (s.sp) q k) (compareCount s j.phase) := by
  have obs := test_observation h
  have pc := pos
  unfold Located at pc
  rw [pc] at obs
  have same : compareCount s j.phase = (testBlock j.phase).eval s := by cases j <;> rfl
  rw [atTest,← obs,same]
  apply ctx.block pos
  · rw [← same]
    exact h.compare.stable.status.trans ctx.live
  rw [obs,testEvents]
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · exact IndexMark.straight ctx.held _ (by cases j <;> decide +kernel) _ _
  obtain rfl := List.mem_singleton.mp he
  rw [BitVec.add_assoc,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
  exact IndexMark.straight ctx.held _ (by cases j <;> decide +kernel) _ _

#print axioms checked_test
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
